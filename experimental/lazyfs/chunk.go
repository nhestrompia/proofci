package main

import (
	"archive/tar"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"hash"
	"io"
	"os"
	"path"
	"sort"
	"strings"

	"github.com/klauspost/compress/zstd"
)

type chunkWriter struct {
	pack       *os.File
	packHash   hash.Hash
	offset     int64
	level      int
	chunkSize  int64
	chunks     map[string]Chunk
	compressed map[string][]byte
}

func newChunkWriter(packPath string, chunkSize int64) (*chunkWriter, error) {
	pack, err := os.Create(packPath)
	if err != nil {
		return nil, err
	}
	return &chunkWriter{
		pack:       pack,
		packHash:   sha256.New(),
		chunkSize:  chunkSize,
		chunks:     map[string]Chunk{},
		compressed: map[string][]byte{},
	}, nil
}

func (cw *chunkWriter) add(buf []byte) (string, error) {
	sum := sha256.Sum256(buf)
	key := hex.EncodeToString(sum[:])
	if _, ok := cw.chunks[key]; ok {
		return key, nil
	}
	enc, err := zstd.NewWriter(nil, zstd.WithEncoderLevel(zstd.EncoderLevelFromZstd(9)))
	if err != nil {
		return "", err
	}
	compressed := enc.EncodeAll(buf, nil)
	enc.Close()
	if _, err := cw.pack.Write(compressed); err != nil {
		return "", err
	}
	_, _ = cw.packHash.Write(compressed)
	cw.chunks[key] = Chunk{Offset: cw.offset, Length: int64(len(compressed)), Raw: int64(len(buf))}
	cw.offset += int64(len(compressed))
	return key, nil
}

func cleanTarPath(name string) string {
	name = path.Clean("/" + strings.TrimPrefix(name, "/"))
	return name
}

func chunkTar(manifestPath, plainManifestPath, packPath, sourceImage, toolPath string, chunkSize int64, input io.Reader) error {
	cw, err := newChunkWriter(packPath, chunkSize)
	if err != nil {
		return err
	}
	tr := tar.NewReader(input)
	entriesByPath := map[string]*ManifestEntry{}
	var order []string
	var hardlinks []*ManifestEntry
	for {
		hdr, err := tr.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			return fmt.Errorf("read export tar: %w", err)
		}
		name := cleanTarPath(hdr.Name)
		if name == "/" {
			continue
		}
		mode := uint32(hdr.Mode) & 07777
		entry := &ManifestEntry{
			Path: name, Mode: mode, UID: uint32(hdr.Uid), GID: uint32(hdr.Gid),
			Mtime: hdr.ModTime.Unix(),
		}
		switch hdr.Typeflag {
		case tar.TypeDir:
			entry.Type = "dir"
			entry.Mode |= 040000
		case tar.TypeReg, tar.TypeRegA:
			entry.Type = "file"
			entry.Mode |= 0100000
			entry.Size = hdr.Size
			remaining := hdr.Size
			for remaining > 0 {
				want := cw.chunkSize
				if remaining < want {
					want = remaining
				}
				buf := make([]byte, want)
				if _, err := io.ReadFull(tr, buf); err != nil {
					return fmt.Errorf("read %s: %w", name, err)
				}
				key, err := cw.add(buf)
				if err != nil {
					return err
				}
				entry.Chunks = append(entry.Chunks, key)
				remaining -= want
			}
		case tar.TypeSymlink:
			entry.Type = "symlink"
			entry.Mode |= 0120777
			entry.LinkName = hdr.Linkname
		case tar.TypeLink:
			// A read-only filesystem does not need hardlink identity. Resolve it
			// to a second file entry after the target's chunks are known.
			entry.Type = "hardlink"
			entry.Mode |= 0100000
			entry.LinkName = cleanTarPath(hdr.Linkname)
			hardlinks = append(hardlinks, entry)
		case tar.TypeChar, tar.TypeBlock, tar.TypeFifo:
			// Device nodes are supplied by the runtime's /dev, not copied from
			// the image. FIFOs are not used by the toolchain filesystem.
			continue
		default:
			return fmt.Errorf("unsupported tar entry %s type %d", name, hdr.Typeflag)
		}
		if _, exists := entriesByPath[name]; !exists {
			order = append(order, name)
		}
		entriesByPath[name] = entry
	}
	for _, link := range hardlinks {
		target, ok := entriesByPath[link.LinkName]
		if !ok || target.Type != "file" {
			return fmt.Errorf("hardlink %s target %s is unavailable", link.Path, link.LinkName)
		}
		link.Type = "file"
		link.Size = target.Size
		link.Chunks = append([]string(nil), target.Chunks...)
	}
	if err := cw.pack.Close(); err != nil {
		return err
	}
	sort.Strings(order)
	entries := make([]ManifestEntry, 0, len(order))
	for _, name := range order {
		entries = append(entries, *entriesByPath[name])
	}
	artifacts := map[string]string{}
	if toolPath != "" {
		tool, err := os.ReadFile(toolPath)
		if err != nil {
			return err
		}
		sum := sha256.Sum256(tool)
		artifacts["lazyfs"] = hex.EncodeToString(sum[:])
	}
	manifest := Manifest{
		Schema:      "proofci-lazyfs-v1",
		SourceImage: sourceImage,
		PackSHA256:  hex.EncodeToString(cw.packHash.Sum(nil)),
		ChunkSize:   chunkSize,
		Artifacts:   artifacts,
		Entries:     entries,
		Chunks:      cw.chunks,
	}
	plain, err := json.Marshal(manifest)
	if err != nil {
		return err
	}
	enc, err := zstd.NewWriter(nil, zstd.WithEncoderLevel(zstd.EncoderLevelFromZstd(9)))
	if err != nil {
		return err
	}
	compressed := enc.EncodeAll(plain, nil)
	enc.Close()
	if plainManifestPath != "" {
		if err := os.WriteFile(plainManifestPath, plain, 0644); err != nil {
			return err
		}
	}
	if err := os.WriteFile(manifestPath, compressed, 0644); err != nil {
		return err
	}
	fmt.Printf("entries=%d chunks=%d pack_bytes=%d manifest_bytes=%d manifest_zstd_bytes=%d pack_sha256=%s\n",
		len(entries), len(manifest.Chunks), cw.offset, len(plain), len(compressed), manifest.PackSHA256)
	return nil
}

func chunkMain(args []string) error {
	fs := flag.NewFlagSet("chunk", flag.ExitOnError)
	manifest := fs.String("manifest", "", "write compressed manifest here")
	plainManifest := fs.String("plain-manifest", "", "also write the uncompressed authenticated manifest here")
	pack := fs.String("pack", "", "write chunk pack here")
	source := fs.String("source-image", "", "attested immutable source image digest")
	chunkSize := fs.Int64("chunk-size", 256*1024, "uncompressed file chunk size")
	tool := fs.String("tool-binary", "", "lazyfs binary whose sha256 is recorded in the authenticated manifest")
	_ = fs.Parse(args)
	if *manifest == "" || *pack == "" || *source == "" {
		return fmt.Errorf("chunk requires -manifest, -pack and -source-image")
	}
	if *chunkSize < 4096 || *chunkSize > 16*1024*1024 {
		return fmt.Errorf("unsafe chunk size %d", *chunkSize)
	}
	return chunkTar(*manifest, *plainManifest, *pack, *source, *tool, *chunkSize, os.Stdin)
}
