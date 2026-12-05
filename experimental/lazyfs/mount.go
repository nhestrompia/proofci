package main

import (
	"container/list"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/hanwen/go-fuse/v2/fs"
	"github.com/hanwen/go-fuse/v2/fuse"
	"github.com/klauspost/compress/zstd"
)

type ociDescriptor struct {
	MediaType   string            `json:"mediaType"`
	Digest      string            `json:"digest"`
	Size        int64             `json:"size"`
	Annotations map[string]string `json:"annotations"`
}

type ociManifest struct {
	MediaType string          `json:"mediaType"`
	Layers    []ociDescriptor `json:"layers"`
}

type registryClient struct {
	repo        string
	client      *http.Client
	redirectURL string
	redirectMu  sync.Mutex
	token       string
	mu          sync.Mutex
}

func digestHex(digest string) string {
	return strings.TrimPrefix(digest, "sha256:")
}

func (rc *registryClient) pullToken() (string, error) {
	rc.mu.Lock()
	defer rc.mu.Unlock()
	if rc.token != "" {
		return rc.token, nil
	}
	url := "https://ghcr.io/token?scope=repository:" + rc.repo + ":pull"
	resp, err := rc.client.Get(url)
	if err != nil {
		return "", err
	}
	defer resp.Body.Close()
	if resp.StatusCode != 200 {
		return "", fmt.Errorf("registry token status %s", resp.Status)
	}
	var body struct {
		Token string `json:"token"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&body); err != nil {
		return "", err
	}
	if body.Token == "" {
		return "", errors.New("registry returned an empty pull token")
	}
	rc.token = body.Token
	return body.Token, nil
}

func (rc *registryClient) readResponse(req *http.Request) ([]byte, int, http.Header, error) {
	resp, err := rc.client.Do(req)
	if err != nil {
		return nil, 0, nil, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		return nil, resp.StatusCode, nil, err
	}
	return body, resp.StatusCode, resp.Header, nil
}

func (rc *registryClient) get(url string, rangeHeader string) ([]byte, int, error) {
	token, err := rc.pullToken()
	if err != nil {
		return nil, 0, err
	}
	req, err := http.NewRequest("GET", url, nil)
	if err != nil {
		return nil, 0, err
	}
	req.Header.Set("Authorization", "Bearer "+token)
	if rangeHeader != "" {
		req.Header.Set("Range", rangeHeader)
	}
	body, status, _, err := rc.readResponse(req)
	return body, status, err
}

func (rc *registryClient) rangeGet(url string, rangeHeader string) ([]byte, int, error) {
	rc.redirectMu.Lock()
	direct := rc.redirectURL
	rc.redirectMu.Unlock()
	if direct != "" && strings.HasPrefix(url, "https://ghcr.io/v2/") {
		req, err := http.NewRequest("GET", direct, nil)
		if err == nil {
			req.Header.Set("Range", rangeHeader)
			body, status, _, err := rc.readResponse(req)
			if err == nil && status == 206 {
				return body, status, nil
			}
			if err == nil && status != 403 && status != 401 {
				return body, status, nil
			}
		}
		rc.redirectMu.Lock()
		rc.redirectURL = ""
		rc.redirectMu.Unlock()
	}

	token, err := rc.pullToken()
	if err != nil {
		return nil, 0, err
	}
	req, err := http.NewRequest("GET", url, nil)
	if err != nil {
		return nil, 0, err
	}
	req.Header.Set("Authorization", "Bearer "+token)
	req.Header.Set("Range", rangeHeader)
	client := *rc.client
	client.CheckRedirect = func(req *http.Request, via []*http.Request) error {
		return http.ErrUseLastResponse
	}
	resp, err := client.Do(req)
	if err != nil {
		return nil, 0, err
	}
	defer resp.Body.Close()
	if (resp.StatusCode == 307 || resp.StatusCode == 308) && resp.Header.Get("Location") != "" {
		location := resp.Header.Get("Location")
		_, _ = io.Copy(io.Discard, resp.Body)
		rc.redirectMu.Lock()
		rc.redirectURL = location
		rc.redirectMu.Unlock()
		direct, err := http.NewRequest("GET", location, nil)
		if err != nil {
			return nil, 0, err
		}
		direct.Header.Set("Range", rangeHeader)
		body, status, _, err := rc.readResponse(direct)
		return body, status, err
	}
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		return nil, resp.StatusCode, err
	}
	return body, resp.StatusCode, nil
}

func verifyDigest(body []byte, digest, what string) error {
	sum := sha256.Sum256(body)
	if hex.EncodeToString(sum[:]) != digestHex(digest) {
		return fmt.Errorf("%s digest mismatch", what)
	}
	return nil
}

func (rc *registryClient) blob(digest, what string) ([]byte, error) {
	url := "https://ghcr.io/v2/" + rc.repo + "/blobs/" + digest
	body, status, err := rc.get(url, "")
	if err != nil {
		return nil, err
	}
	if status != 200 {
		return nil, fmt.Errorf("%s fetch status %d", what, status)
	}
	if err := verifyDigest(body, digest, what); err != nil {
		return nil, err
	}
	return body, nil
}

func (rc *registryClient) artifact(artifactDigest string) (*ociManifest, error) {
	url := "https://ghcr.io/v2/" + rc.repo + "/manifests/" + artifactDigest
	token, err := rc.pullToken()
	if err != nil {
		return nil, err
	}
	req, err := http.NewRequest("GET", url, nil)
	if err != nil {
		return nil, err
	}
	req.Header.Set("Authorization", "Bearer "+token)
	req.Header.Set("Accept", "application/vnd.oci.image.manifest.v1+json")
	resp, err := rc.client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		return nil, err
	}
	if resp.StatusCode != 200 {
		return nil, fmt.Errorf("artifact manifest fetch status %d", resp.StatusCode)
	}
	if err := verifyDigest(body, artifactDigest, "artifact manifest"); err != nil {
		return nil, err
	}
	var man ociManifest
	if err := json.Unmarshal(body, &man); err != nil {
		return nil, err
	}
	return &man, nil
}

type inflightChunk struct {
	done chan struct{}
	data []byte
	err  error
}

type inflightBlock struct {
	done chan struct{}
	err  error
}

type packChunk struct {
	hash string
	meta Chunk
}

type prefetchRequest struct {
	hash string
}

type lazyFS struct {
	manifest   *Manifest
	rc         *registryClient
	packDigest string
	packFile   string
	cacheDir   string
	blockSize  int64
	packSize   int64
	offsets    []int64
	byOffset   map[int64]packChunk
	memLimit   int64

	memMu     sync.Mutex
	memChunks map[string]*list.Element
	memBytes  int64
	memOrder  *list.List

	mu            sync.Mutex
	inflight      map[string]*inflightChunk
	blockInflight map[int64]*inflightBlock
	queue         chan prefetchRequest
	queued        sync.Map
	statsMu       sync.Mutex
	stats         runtimeStats
}

type runtimeStats struct {
	ChunksFetched   int64 `json:"chunks_fetched"`
	BlocksFetched   int64 `json:"blocks_fetched"`
	CompressedBytes int64 `json:"compressed_bytes"`
	RawBytes        int64 `json:"raw_bytes"`
	CacheHits       int64 `json:"cache_hits"`
	PrefetchHits    int64 `json:"prefetch_hits"`
	Requests        int64 `json:"requests"`
}

func (lfs *lazyFS) addStats(fetched, blocks, compressed, raw, hits, requests int64) {
	lfs.statsMu.Lock()
	lfs.stats.ChunksFetched += fetched
	lfs.stats.BlocksFetched += blocks
	lfs.stats.CompressedBytes += compressed
	lfs.stats.RawBytes += raw
	lfs.stats.CacheHits += hits
	lfs.stats.Requests += requests
	lfs.statsMu.Unlock()
}

func (lfs *lazyFS) writeStats(path string) {
	lfs.statsMu.Lock()
	body, _ := json.Marshal(lfs.stats)
	lfs.statsMu.Unlock()
	_ = os.WriteFile(path, append(body, '\n'), 0644)
}

func (lfs *lazyFS) fetchRange(offset, length int64) ([]byte, error) {
	if lfs.packFile != "" {
		f, err := os.Open(lfs.packFile)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		body := make([]byte, length)
		if _, err := f.ReadAt(body, offset); err != nil {
			return nil, err
		}
		return body, nil
	}
	url := "https://ghcr.io/v2/" + lfs.rc.repo + "/blobs/" + lfs.packDigest
	rangeHeader := fmt.Sprintf("bytes=%d-%d", offset, offset+length-1)
	for attempt := 0; attempt < 3; attempt++ {
		body, status, err := lfs.rc.rangeGet(url, rangeHeader)
		if err == nil && status == 206 && int64(len(body)) == length {
			lfs.addStats(0, 0, length, 0, 0, 1)
			return body, nil
		}
		if err == nil {
			err = fmt.Errorf("pack range status %d length %d, want 206 length %d", status, len(body), length)
		}
		if attempt == 2 {
			return nil, err
		}
		time.Sleep(time.Duration(100+attempt*200) * time.Millisecond)
	}
	panic("unreachable")
}

type memoryChunk struct {
	key  string
	data []byte
}

func (lfs *lazyFS) memoryGet(key string) ([]byte, bool) {
	lfs.memMu.Lock()
	defer lfs.memMu.Unlock()
	if lfs.memChunks == nil || lfs.memOrder == nil {
		return nil, false
	}
	element := lfs.memChunks[key]
	if element == nil {
		return nil, false
	}
	lfs.memOrder.MoveToFront(element)
	return element.Value.(memoryChunk).data, true
}

func (lfs *lazyFS) memoryPut(key string, data []byte) {
	if lfs.memLimit <= 0 || int64(len(data)) > lfs.memLimit {
		return
	}
	lfs.memMu.Lock()
	defer lfs.memMu.Unlock()
	if lfs.memChunks == nil {
		lfs.memChunks = map[string]*list.Element{}
	}
	if lfs.memOrder == nil {
		lfs.memOrder = list.New()
	}
	if element := lfs.memChunks[key]; element != nil {
		lfs.memOrder.MoveToFront(element)
		return
	}
	element := lfs.memOrder.PushFront(memoryChunk{key: key, data: data})
	lfs.memChunks[key] = element
	lfs.memBytes += int64(len(data))
	for lfs.memBytes > lfs.memLimit {
		oldest := lfs.memOrder.Back()
		if oldest == nil {
			break
		}
		chunk := oldest.Value.(memoryChunk)
		lfs.memBytes -= int64(len(chunk.data))
		delete(lfs.memChunks, chunk.key)
		lfs.memOrder.Remove(oldest)
	}
}

func (lfs *lazyFS) readCache(key string, rawLen int64) ([]byte, bool) {
	if data, ok := lfs.memoryGet(key); ok && int64(len(data)) == rawLen {
		return data, true
	}
	path := filepath.Join(lfs.cacheDir, key)
	data, err := os.ReadFile(path)
	if err != nil || int64(len(data)) != rawLen {
		return nil, false
	}
	sum := sha256.Sum256(data)
	if hex.EncodeToString(sum[:]) != key {
		_ = os.Remove(path)
		return nil, false
	}
	return data, true
}

func (lfs *lazyFS) decodeAndCache(key string, meta Chunk, compressed []byte) ([]byte, error) {
	decoder, err := zstd.NewReader(nil)
	if err != nil {
		return nil, err
	}
	data, err := decoder.DecodeAll(compressed, nil)
	decoder.Close()
	if err != nil {
		return nil, fmt.Errorf("chunk %s does not decompress: %w", key, err)
	}
	if int64(len(data)) != meta.Raw {
		return nil, fmt.Errorf("chunk %s raw length %d, want %d", key, len(data), meta.Raw)
	}
	sum := sha256.Sum256(data)
	if hex.EncodeToString(sum[:]) != key {
		return nil, fmt.Errorf("chunk %s content hash mismatch", key)
	}
	lfs.memoryPut(key, data)
	tmp := filepath.Join(lfs.cacheDir, ".tmp-"+key)
	if err := os.WriteFile(tmp, data, 0644); err != nil {
		return nil, err
	}
	if err := os.Rename(tmp, filepath.Join(lfs.cacheDir, key)); err != nil {
		return nil, err
	}
	lfs.addStats(1, 0, 0, meta.Raw, 0, 0)
	return data, nil
}

func (lfs *lazyFS) blockMarker(index int64) string {
	return filepath.Join(lfs.cacheDir, fmt.Sprintf(".block-%012x", index))
}

func (lfs *lazyFS) blockChunks(start, end int64) []packChunk {
	first := sort.Search(len(lfs.offsets), func(i int) bool { return lfs.offsets[i] >= start })
	chunks := []packChunk{}
	for i := first; i < len(lfs.offsets); i++ {
		offset := lfs.offsets[i]
		if offset >= end {
			break
		}
		chunk := lfs.byOffset[offset]
		if offset+chunk.meta.Length <= end {
			chunks = append(chunks, chunk)
		}
	}
	return chunks
}

func (lfs *lazyFS) fetchBlock(index int64) error {
	start := index * lfs.blockSize
	end := start + lfs.blockSize
	if end > lfs.packSize {
		end = lfs.packSize
	}
	if start < 0 || start >= end {
		return fmt.Errorf("pack block %d outside authenticated pack", index)
	}
	body, err := lfs.fetchRange(start, end-start)
	if err != nil {
		return err
	}
	for _, chunk := range lfs.blockChunks(start, end) {
		compressedBegin := chunk.meta.Offset - start
		compressedEnd := compressedBegin + chunk.meta.Length
		if compressedBegin < 0 || compressedEnd > int64(len(body)) {
			return fmt.Errorf("chunk %s escapes pack block %d", chunk.hash, index)
		}
		if _, err := lfs.decodeAndCache(chunk.hash, chunk.meta, body[compressedBegin:compressedEnd]); err != nil {
			return err
		}
	}
	if err := os.WriteFile(lfs.blockMarker(index), []byte("done\n"), 0644); err != nil {
		return err
	}
	lfs.addStats(0, 1, 0, 0, 0, 0)
	return nil
}

func (lfs *lazyFS) ensureBlock(index int64) error {
	if _, err := os.Stat(lfs.blockMarker(index)); err == nil {
		return nil
	}
	lfs.mu.Lock()
	if existing := lfs.blockInflight[index]; existing != nil {
		lfs.mu.Unlock()
		<-existing.done
		return existing.err
	}
	flight := &inflightBlock{done: make(chan struct{})}
	lfs.blockInflight[index] = flight
	lfs.mu.Unlock()
	flight.err = lfs.fetchBlock(index)
	lfs.mu.Lock()
	delete(lfs.blockInflight, index)
	lfs.mu.Unlock()
	close(flight.done)
	return flight.err
}

func (lfs *lazyFS) fetchAndCache(key string) ([]byte, error) {
	meta, ok := lfs.manifest.Chunks[key]
	if !ok {
		return nil, fmt.Errorf("chunk %s missing from authenticated manifest", key)
	}
	if data, ok := lfs.readCache(key, meta.Raw); ok {
		lfs.addStats(0, 0, 0, 0, 1, 0)
		return data, nil
	}
	firstBlock := meta.Offset / lfs.blockSize
	lastBlock := (meta.Offset + meta.Length - 1) / lfs.blockSize
	if firstBlock == lastBlock {
		if err := lfs.ensureBlock(firstBlock); err != nil {
			return nil, err
		}
		if data, ok := lfs.readCache(key, meta.Raw); ok {
			lfs.addStats(0, 0, 0, 0, 1, 0)
			return data, nil
		}
		return nil, fmt.Errorf("chunk %s missing after authenticated pack block fetch", key)
	}
	compressed, err := lfs.fetchRange(meta.Offset, meta.Length)
	if err != nil {
		return nil, err
	}
	return lfs.decodeAndCache(key, meta, compressed)
}

func (lfs *lazyFS) chunk(key string) ([]byte, error) {
	lfs.mu.Lock()
	if existing := lfs.inflight[key]; existing != nil {
		lfs.mu.Unlock()
		<-existing.done
		return existing.data, existing.err
	}
	flight := &inflightChunk{done: make(chan struct{})}
	lfs.inflight[key] = flight
	lfs.mu.Unlock()
	flight.data, flight.err = lfs.fetchAndCache(key)
	lfs.mu.Lock()
	delete(lfs.inflight, key)
	lfs.mu.Unlock()
	close(flight.done)
	if flight.err != nil {
		return nil, flight.err
	}
	return flight.data, nil
}

func (lfs *lazyFS) prefetch(key string) {
	if key == "" {
		return
	}
	if _, loaded := lfs.queued.LoadOrStore(key, true); loaded {
		return
	}
	select {
	case lfs.queue <- prefetchRequest{hash: key}:
	default:
		lfs.queued.Delete(key)
	}
}

func (lfs *lazyFS) prefetchWorker() {
	for req := range lfs.queue {
		_, _ = lfs.chunk(req.hash)
		lfs.queued.Delete(req.hash)
	}
}

func (lfs *lazyFS) prefetchPack(workers int) {
	blocks := (lfs.packSize + lfs.blockSize - 1) / lfs.blockSize
	var next atomic.Int64
	for worker := 0; worker < workers; worker++ {
		go func() {
			for {
				index := next.Add(1) - 1
				if index >= blocks {
					return
				}
				_ = lfs.ensureBlock(index)
			}
		}()
	}
}

type lazyNode struct {
	fs.Inode
	entry  ManifestEntry
	owners *lazyFS
}

type lazyRoot struct {
	lazyNode
	ino uint64
}

func entryStableType(entry *ManifestEntry) uint32 {
	switch entry.Type {
	case "dir":
		return fuse.S_IFDIR
	case "symlink":
		return fuse.S_IFLNK
	default:
		return fuse.S_IFREG
	}
}

func (root *lazyRoot) OnAdd(ctx context.Context) {
	byPath := map[string]ManifestEntry{}
	for _, entry := range root.owners.manifest.Entries {
		byPath[entry.Path] = entry
	}
	root.ino = 1
	for _, entry := range root.owners.manifest.Entries {
		trimmed := strings.Trim(entry.Path, "/")
		if trimmed == "" {
			continue
		}
		parts := strings.Split(trimmed, "/")
		p := &root.Inode
		for i, component := range parts {
			currentPath := "/" + strings.Join(parts[:i+1], "/")
			ch := p.GetChild(component)
			if ch == nil {
				childEntry, ok := byPath[currentPath]
				if !ok {
					childEntry = ManifestEntry{Path: currentPath, Type: "dir", Mode: 040755, Mtime: entry.Mtime}
				}
				root.ino++
				node := &lazyNode{entry: childEntry, owners: root.owners}
				ch = p.NewPersistentInode(ctx, node, fs.StableAttr{Mode: entryStableType(&childEntry), Ino: root.ino})
				p.AddChild(component, ch, true)
			}
			p = ch
		}
	}
}

func (n *lazyNode) Getattr(ctx context.Context, f fs.FileHandle, out *fuse.AttrOut) syscall.Errno {
	out.Mode = n.entry.Mode
	out.Nlink = 1
	if n.entry.Type == "dir" {
		out.Nlink = 2
	}
	out.Owner.Uid = n.entry.UID
	out.Owner.Gid = n.entry.GID
	out.Mtime = uint64(n.entry.Mtime)
	out.Atime = out.Mtime
	out.Ctime = out.Mtime
	out.Size = uint64(n.entry.Size)
	if n.entry.Type == "symlink" {
		out.Size = uint64(len(n.entry.LinkName))
	}
	out.Blksize = 4096
	out.Blocks = (out.Size + 511) / 512
	return 0
}

func (n *lazyNode) Readlink(ctx context.Context) ([]byte, syscall.Errno) {
	if n.entry.Type != "symlink" {
		return nil, syscall.EINVAL
	}
	return []byte(n.entry.LinkName), 0
}

func (n *lazyNode) Open(ctx context.Context, flags uint32) (fs.FileHandle, uint32, syscall.Errno) {
	if n.entry.Type != "file" {
		return nil, 0, syscall.EISDIR
	}
	if flags&syscall.O_ACCMODE != syscall.O_RDONLY {
		return nil, 0, syscall.EROFS
	}
	for i := int64(0); i < int64(len(n.entry.Chunks)) && i < 8; i++ {
		n.owners.prefetch(n.entry.Chunks[i])
	}
	return nil, fuse.FOPEN_KEEP_CACHE, 0
}

func (n *lazyNode) prefetchAhead(fromChunk int64) {
	for i := int64(1); i <= 16; i++ {
		idx := fromChunk + i
		if idx >= int64(len(n.entry.Chunks)) {
			break
		}
		n.owners.prefetch(n.entry.Chunks[idx])
	}
}

func (n *lazyNode) Read(ctx context.Context, f fs.FileHandle, dest []byte, off int64) (fuse.ReadResult, syscall.Errno) {
	if off < 0 || off >= n.entry.Size || len(dest) == 0 {
		return fuse.ReadResultData(nil), 0
	}
	end := off + int64(len(dest))
	if end > n.entry.Size {
		end = n.entry.Size
	}
	chunkSize := n.owners.manifest.ChunkSize
	out := make([]byte, 0, end-off)
	pos := off
	for pos < end {
		idx := pos / chunkSize
		if idx >= int64(len(n.entry.Chunks)) {
			return nil, syscall.EIO
		}
		data, err := n.owners.chunk(n.entry.Chunks[idx])
		if err != nil {
			return nil, syscall.EIO
		}
		start := pos - idx*chunkSize
		amount := int64(len(data)) - start
		if remaining := end - pos; amount > remaining {
			amount = remaining
		}
		out = append(out, data[start:start+amount]...)
		pos += amount
		n.prefetchAhead(idx)
	}
	return fuse.ReadResultData(out), 0
}

func indexChunks(manifest *Manifest) (int64, []int64, map[int64]packChunk, error) {
	byOffset := map[int64]packChunk{}
	var offsets []int64
	var packSize int64
	for hash, meta := range manifest.Chunks {
		if meta.Offset < 0 || meta.Length <= 0 || meta.Raw <= 0 {
			return 0, nil, nil, fmt.Errorf("chunk %s has invalid pack geometry", hash)
		}
		if _, exists := byOffset[meta.Offset]; exists {
			return 0, nil, nil, fmt.Errorf("chunk %s duplicates pack offset %d", hash, meta.Offset)
		}
		byOffset[meta.Offset] = packChunk{hash: hash, meta: meta}
		offsets = append(offsets, meta.Offset)
		if end := meta.Offset + meta.Length; end > packSize {
			packSize = end
		}
	}
	sort.Slice(offsets, func(i, j int) bool { return offsets[i] < offsets[j] })
	return packSize, offsets, byOffset, nil
}

func loadManifest(rc *registryClient, artifactDigest, sourceDigest string) (*Manifest, string, error) {
	artifact, err := rc.artifact(artifactDigest)
	if err != nil {
		return nil, "", err
	}
	var manifestDesc, packDesc *ociDescriptor
	for i := range artifact.Layers {
		layer := &artifact.Layers[i]
		title := layer.Annotations["org.opencontainers.image.title"]
		switch title {
		case "manifest.json.zst":
			manifestDesc = layer
		case "pack.bin":
			packDesc = layer
		}
	}
	if manifestDesc == nil || packDesc == nil {
		return nil, "", errors.New("attested artifact does not contain manifest.json.zst and pack.bin")
	}
	compressed, err := rc.blob(manifestDesc.Digest, "filesystem manifest")
	if err != nil {
		return nil, "", err
	}
	decoder, err := zstd.NewReader(nil)
	if err != nil {
		return nil, "", err
	}
	plain, err := decoder.DecodeAll(compressed, nil)
	if err != nil {
		return nil, "", fmt.Errorf("filesystem manifest does not decompress: %w", err)
	}
	var man Manifest
	if err := json.Unmarshal(plain, &man); err != nil {
		return nil, "", fmt.Errorf("filesystem manifest is invalid: %w", err)
	}
	if man.Schema != "proofci-lazyfs-v1" || man.ChunkSize <= 0 || len(man.Chunks) == 0 {
		return nil, "", errors.New("filesystem manifest schema or chunk table is invalid")
	}
	if digestHex(packDesc.Digest) != digestHex(man.PackSHA256) {
		return nil, "", errors.New("authenticated manifest and artifact pack digest differ")
	}
	if sourceDigest != "" && !strings.HasSuffix(man.SourceImage, "@sha256:"+digestHex(sourceDigest)) && man.SourceImage != sourceDigest {
		return nil, "", fmt.Errorf("lazy filesystem is for %s, not expected source image %s", man.SourceImage, sourceDigest)
	}
	return &man, packDesc.Digest, nil
}

func mountMain(args []string) error {
	flags := flag.NewFlagSet("mount", flag.ExitOnError)
	repo := flags.String("repo", "", "OCI repository containing the attested lazyfs artifact")
	artifact := flags.String("artifact", "", "attested OCI artifact digest (sha256:...)")
	source := flags.String("source-image", "", "expected attested production image digest or reference")
	mountpoint := flags.String("mountpoint", "", "empty directory to mount")
	cache := flags.String("cache", "", "host chunk cache directory")
	stats := flags.String("stats", "", "write runtime transfer statistics here on unmount")
	manifestFile := flags.String("manifest-file", "", "integration test only: read a local compressed manifest")
	packFile := flags.String("pack-file", "", "integration test only: read chunks from a local pack file")
	debug := flags.Bool("debug", false, "debug FUSE traffic")
	workers := flags.Int("workers", 12, "parallel chunk prefetch workers")
	blockSize := flags.Int64("block", 4*1024*1024, "compressed pack prefetch block size in bytes")
	memoryCache := flags.Int64("memory-cache", 512*1024*1024, "authenticated in-memory chunk cache bytes")
	backgroundWorkers := flags.Int("background-workers", 0, "parallel whole-pack background prefetch workers")
	flags.Parse(args)
	if *mountpoint == "" || *cache == "" {
		return errors.New("mount requires -mountpoint and -cache")
	}
	localTest := *manifestFile != "" || *packFile != ""
	if !localTest && (*repo == "" || *artifact == "") {
		return errors.New("mount requires -repo and -artifact")
	}
	if *packFile == "" && *repo == "" {
		return errors.New("mount requires -repo unless -pack-file is used")
	}
	if err := os.MkdirAll(*cache, 0755); err != nil {
		return err
	}
	transport := http.DefaultTransport.(*http.Transport).Clone()
	transport.MaxIdleConns = 256
	transport.MaxIdleConnsPerHost = 256
	rc := &registryClient{repo: *repo, client: &http.Client{Timeout: 60 * time.Second, Transport: transport}}
	var manifest *Manifest
	var packDigest string
	if localTest {
		compressed, err := os.ReadFile(*manifestFile)
		if err != nil {
			return err
		}
		dec, err := zstd.NewReader(nil)
		if err != nil {
			return err
		}
		plain := compressed
		if len(compressed) >= 4 && compressed[0] == 0x28 && compressed[1] == 0xb5 && compressed[2] == 0x2f && compressed[3] == 0xfd {
			var err error
			plain, err = dec.DecodeAll(compressed, nil)
			if err != nil {
				return err
			}
		}
		manifest = &Manifest{}
		if err := json.Unmarshal(plain, manifest); err != nil {
			return err
		}
		packDigest = "sha256:" + digestHex(manifest.PackSHA256)
	} else {
		var err error
		manifest, packDigest, err = loadManifest(rc, *artifact, *source)
		if err != nil {
			return err
		}
	}
	packSize, offsets, byOffset, err := indexChunks(manifest)
	if err != nil {
		return err
	}
	if *blockSize < 256*1024 || *blockSize > 64*1024*1024 {
		return fmt.Errorf("unsafe pack block size %d", *blockSize)
	}
	if *memoryCache < 0 || *memoryCache > 2*1024*1024*1024 {
		return fmt.Errorf("unsafe memory cache size %d", *memoryCache)
	}
	lfs := &lazyFS{
		manifest: manifest, rc: rc, packDigest: packDigest, packFile: *packFile, cacheDir: *cache,
		blockSize: *blockSize, packSize: packSize, offsets: offsets, byOffset: byOffset,
		memLimit: *memoryCache, memChunks: map[string]*list.Element{}, memOrder: list.New(),
		inflight: map[string]*inflightChunk{}, blockInflight: map[int64]*inflightBlock{},
		queue: make(chan prefetchRequest, 4096),
	}
	for i := 0; i < *workers; i++ {
		go lfs.prefetchWorker()
	}
	if *backgroundWorkers > 0 {
		lfs.prefetchPack(*backgroundWorkers)
	}
	root := &lazyRoot{lazyNode: lazyNode{entry: ManifestEntry{Path: "/", Type: "dir", Mode: 040755}, owners: lfs}}
	sec := time.Second
	opts := &fs.Options{
		AttrTimeout: &sec, EntryTimeout: &sec, NullPermissions: true,
		MountOptions: fuse.MountOptions{
			AllowOther: true, Debug: *debug, FsName: "proofci-lazyfs", Name: "lazyfs", DirectMountStrict: true,
			Options: []string{"ro", "default_permissions"},
		},
	}
	server, err := fs.Mount(*mountpoint, root, opts)
	if err != nil {
		return fmt.Errorf("mount lazy filesystem: %w", err)
	}
	ready := filepath.Join(*cache, ".mounted")
	_ = os.WriteFile(ready, []byte("ready\n"), 0644)
	c := make(chan os.Signal, 1)
	signalNotify(c)
	go func() {
		<-c
		_ = server.Unmount()
	}()
	server.Wait()
	_ = os.Remove(ready)
	if *stats != "" {
		lfs.writeStats(*stats)
	}
	return nil
}

// Kept in one function so this file builds on non-Linux development hosts too.
func signalNotify(c chan os.Signal) {
	// signal.Notify is indirected to keep the import list small and explicit.
	signalNotifyImpl(c)
}
