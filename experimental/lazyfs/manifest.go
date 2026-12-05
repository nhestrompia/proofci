package main

// Manifest describes a complete flattened verifier root filesystem. File
// contents are fixed-size chunks stored in one pack blob; every uncompressed
// chunk is authenticated by its SHA-256 before use.
type Manifest struct {
	Schema      string            `json:"schema"`
	SourceImage string            `json:"source_image"`
	PackSHA256  string            `json:"pack_sha256"`
	ChunkSize   int64             `json:"chunk_size"`
	Artifacts   map[string]string `json:"artifacts,omitempty"`
	Entries     []ManifestEntry   `json:"entries"`
	Chunks      map[string]Chunk  `json:"chunks"`
}

type ManifestEntry struct {
	Path     string   `json:"path"`
	Type     string   `json:"type"` // dir, file, symlink
	Mode     uint32   `json:"mode"`
	UID      uint32   `json:"uid"`
	GID      uint32   `json:"gid"`
	Size     int64    `json:"size,omitempty"`
	Mtime    int64    `json:"mtime"`
	LinkName string   `json:"link_name,omitempty"`
	Chunks   []string `json:"chunks,omitempty"`
}

type Chunk struct {
	Offset int64 `json:"offset"`
	Length int64 `json:"length"` // compressed length in the pack
	Raw    int64 `json:"raw"`    // uncompressed length
}
