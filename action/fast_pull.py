"""Integrity-checked parallel retrieval of a pinned OCI image.

This is an acceleration for `docker pull`, not a trust decision: every byte is
fetched below a digest already selected by the action, every blob is checked
against that digest, and the image is loaded only after the caller has verified
its signed provenance. Unsupported registries or image shapes fail cleanly so
the caller can use the ordinary Docker pull path.
"""

import concurrent.futures
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

INDEX_TYPES = {
    "application/vnd.oci.image.index.v1+json",
    "application/vnd.docker.distribution.manifest.list.v2+json",
}
MANIFEST_TYPES = {
    "application/vnd.oci.image.manifest.v1+json",
    "application/vnd.docker.distribution.manifest.v2+json",
}
ACCEPT = ", ".join(sorted(INDEX_TYPES | MANIFEST_TYPES))
CHUNK_SIZE = int(os.environ.get("PROOFCI_PULL_CHUNK_BYTES") or 8 * 1024 * 1024)
WORKERS = int(os.environ.get("PROOFCI_PULL_WORKERS") or 16)
RETRIES = 3


class PullUnsupported(RuntimeError):
    pass


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def parse_reference(reference):
    match = re.fullmatch(
        r"(?P<host>[A-Za-z0-9.-]+)/(?P<repo>[A-Za-z0-9._/-]+)@sha256:(?P<digest>[0-9a-f]{64})",
        reference,
    )
    if not match:
        raise PullUnsupported("parallel retrieval needs an immutable ghcr.io digest reference")
    host = match.group("host").lower()
    if host != "ghcr.io":
        raise PullUnsupported(f"parallel retrieval is implemented for ghcr.io, not {host}")
    return host, match.group("repo"), match.group("digest")


def request_json(url, headers=None, token=None):
    request = urllib.request.Request(url, headers=headers or {})
    if token:
        request.add_header("Authorization", "Bearer " + token)
    with urllib.request.urlopen(request, timeout=60) as response:
        return response.read()


def registry_token(repo):
    query = urllib.parse.urlencode({
        "service": "ghcr.io",
        "scope": f"repository:{repo}:pull",
    })
    url = "https://ghcr.io/token?" + query
    request = urllib.request.Request(url)
    token = os.environ.get("GH_TOKEN")
    if token:
        import base64
        request.add_header("Authorization", "Basic " + base64.b64encode(
            ("x-access-token:" + token).encode()).decode())
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)["token"]
    except Exception:
        if not token:
            raise
    # Public packages do not need the GitHub Actions token. Try the anonymous
    # path too rather than making a package-permission detail an availability
    # requirement of the acceleration.
    with urllib.request.urlopen(urllib.request.Request(url), timeout=30) as response:
        return json.load(response)["token"]


def verified_manifest(host, repo, digest, token, media_types):
    url = f"https://{host}/v2/{repo}/manifests/sha256:{digest}"
    body = request_json(url, {"Accept": ACCEPT}, token)
    if sha256(body) != digest:
        raise PullUnsupported("registry returned a manifest whose bytes do not match its digest")
    data = json.loads(body)
    media_type = data.get("mediaType", "")
    if media_type not in media_types:
        raise PullUnsupported(f"unsupported manifest media type {media_type or '<absent>'}")
    return data, body


def host_architecture():
    machine = platform.machine().lower()
    if machine in ("x86_64", "amd64"):
        return "amd64"
    if machine in ("aarch64", "arm64"):
        return "arm64"
    raise PullUnsupported(f"unsupported runner architecture {machine}")


def select_manifest(host, repo, index_digest, token):
    index, _index_body = verified_manifest(host, repo, index_digest, token, INDEX_TYPES)
    arch = host_architecture()
    descriptors = []
    for descriptor in index.get("manifests", []):
        platform_data = descriptor.get("platform") or {}
        if (descriptor.get("mediaType") in MANIFEST_TYPES
                and platform_data.get("os") == "linux"
                and platform_data.get("architecture") == arch):
            descriptors.append(descriptor)
    if len(descriptors) != 1:
        raise PullUnsupported(f"expected one linux/{arch} image manifest, found {len(descriptors)}")
    descriptor = descriptors[0]
    algorithm, separator, value = descriptor["digest"].partition(":")
    if algorithm != "sha256" or separator != ":" or not re.fullmatch(r"[0-9a-f]{64}", value):
        raise PullUnsupported("image manifest does not use a sha256 digest")
    manifest, manifest_body = verified_manifest(host, repo, value, token, MANIFEST_TYPES)
    return manifest, manifest_body, value, arch


def blob_url(host, repo, digest):
    return f"https://{host}/v2/{repo}/blobs/sha256:{digest}"


def fetch_blob(host, repo, digest, token):
    body = request_json(blob_url(host, repo, digest), token=token)
    if sha256(body) != digest:
        raise PullUnsupported(f"blob sha256:{digest} did not match its digest")
    return body


def digest_value(digest):
    algorithm, separator, value = digest.partition(":")
    if algorithm != "sha256" or separator != ":" or not re.fullmatch(r"[0-9a-f]{64}", value):
        raise PullUnsupported(f"unsupported blob digest {digest}")
    return value


def download_range(url, token, start, end, path):
    headers = {"Range": f"bytes={start}-{end}"}
    expected = end - start + 1
    for attempt in range(RETRIES):
        try:
            request = urllib.request.Request(url, headers=headers)
            request.add_header("Authorization", "Bearer " + token)
            with urllib.request.urlopen(request, timeout=120) as response:
                if response.status != 206:
                    raise PullUnsupported(f"range request returned HTTP {response.status}")
                data = response.read()
            if len(data) != expected:
                raise PullUnsupported(f"range request returned {len(data)} of {expected} bytes")
            with open(path, "r+b") as target:
                target.seek(start)
                target.write(data)
            return len(data)
        except (OSError, urllib.error.URLError, PullUnsupported):
            if attempt + 1 == RETRIES:
                raise
            time.sleep(0.4 * (attempt + 1))
    raise AssertionError("unreachable")


def download_layers(host, repo, layers, token, directory):
    tasks = []
    files = []
    for layer_index, layer in enumerate(layers):
        value = digest_value(layer["digest"])
        size = int(layer["size"])
        path = directory / f"layer-{layer_index}.blob"
        with open(path, "wb") as target:
            target.truncate(size)
        files.append({"path": path, "size": size, "digest": value, "media_type": layer.get("mediaType", "")})
        for start in range(0, size, CHUNK_SIZE):
            end = min(size, start + CHUNK_SIZE) - 1
            # Queue large layers first; extraction order remains the manifest order above.
            tasks.append((-size, blob_url(host, repo, value), start, end, path))
    tasks.sort()
    downloaded = 0
    started = time.monotonic()

    def one(task):
        _size, url, start, end, path = task
        return download_range(url, token, start, end, path)

    with concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        for result in pool.map(one, tasks):
            downloaded += result
    for item in files:
        digest = hashlib.sha256()
        with open(item["path"], "rb") as source:
            for chunk in iter(lambda: source.read(1024 * 1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != item["digest"]:
            raise PullUnsupported(f"layer sha256:{item['digest']} did not match its digest")
    seconds = time.monotonic() - started
    return files, {
        "downloaded_bytes": downloaded,
        "range_requests": len(tasks),
        "download_seconds": round(seconds, 3),
        "download_mib_per_second": round(downloaded / 1024 / 1024 / seconds, 1) if seconds else None,
    }


def download(reference, directory):
    host, repo, index_digest = parse_reference(reference)
    token = registry_token(repo)
    manifest, manifest_body, manifest_digest, arch = select_manifest(host, repo, index_digest, token)
    config_digest = digest_value(manifest["config"]["digest"])
    config = fetch_blob(host, repo, config_digest, token)
    layers = []
    for layer in manifest.get("layers", []):
        media_type = layer.get("mediaType", "")
        if "foreign" in media_type or "nondistributable" in media_type:
            raise PullUnsupported("foreign layers are not supported")
        layers.append(layer)
    if not layers:
        raise PullUnsupported("the image has no filesystem layers")
    files, metrics = download_layers(host, repo, layers, token, directory)
    state = {
        "schema": "proofci-fast-pull-v1",
        "reference": reference,
        "manifest_digest": manifest_digest,
        "architecture": arch,
        "config": config.decode(),
        "config_digest": config_digest,
        "manifest": manifest_body.decode(),
        "manifest_media_type": manifest.get("mediaType", "application/vnd.oci.image.manifest.v1+json"),
        "layers": [
            {"path": item["path"].name, "size": item["size"], "digest": item["digest"],
             "media_type": item["media_type"]}
            for item in files
        ],
        "metrics": metrics,
    }
    (directory / "state.json").write_text(json.dumps(state))
    print(f"Downloaded {metrics['downloaded_bytes'] / 1024 / 1024:.1f} MiB in "
          f"{metrics['download_seconds']:.1f}s using {metrics['range_requests']} verified ranges "
          f"({metrics['download_mib_per_second']} MiB/s)")
    return 0


def add_bytes(tar, name, data):
    info = tarfile.TarInfo(name)
    info.size = len(data)
    info.mode = 0o644
    tar.addfile(info, __import__("io").BytesIO(data))


def add_file(tar, name, path):
    info = tarfile.TarInfo(name)
    info.size = path.stat().st_size
    info.mode = 0o644
    with open(path, "rb") as source:
        tar.addfile(info, source)


def load(directory, tag):
    state_path = directory / "state.json"
    if not state_path.is_file():
        raise PullUnsupported("parallel retrieval state is missing")
    state = json.loads(state_path.read_text())
    metrics = dict(state.get("metrics") or {})
    started = time.monotonic()
    process = subprocess.Popen(["docker", "load"], stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert process.stdin is not None
    try:
        with tarfile.open(fileobj=process.stdin, mode="w|") as tar:
            config_name = "blobs/sha256/" + state["config_digest"]
            manifest_name = "blobs/sha256/" + state["manifest_digest"]
            add_bytes(tar, "oci-layout", b'{"imageLayoutVersion":"1.0.0"}')
            index = {
                "schemaVersion": 2,
                "mediaType": "application/vnd.oci.image.index.v1+json",
                "manifests": [{
                    "mediaType": state.get("manifest_media_type") or "application/vnd.oci.image.manifest.v1+json",
                    "digest": "sha256:" + state["manifest_digest"],
                    "size": len(state["manifest"].encode()),
                    "annotations": {
                        "io.containerd.image.name": tag,
                        "org.opencontainers.image.ref.name": tag.rsplit(":", 1)[-1],
                    },
                }],
            }
            add_bytes(tar, "index.json", json.dumps(index, separators=(",", ":")).encode())
            add_bytes(tar, manifest_name, state["manifest"].encode())
            add_bytes(tar, config_name, state["config"].encode())
            layer_names = []
            for layer in state["layers"]:
                name = "blobs/sha256/" + layer["digest"]
                layer_names.append(name)
                add_file(tar, name, directory / layer["path"])
            manifest = [{
                "Config": config_name,
                "RepoTags": [tag],
                "Layers": layer_names,
            }]
            add_bytes(tar, "manifest.json", json.dumps(manifest, separators=(",", ":")).encode())
    except BrokenPipeError:
        pass
    try:
        process.stdin.close()
    except BrokenPipeError:
        pass
    output = process.stdout.read().decode("utf-8", "replace") if process.stdout else ""
    status = process.wait()
    if status != 0:
        raise PullUnsupported("docker load rejected the reconstructed image: " + output[-1000:])
    metrics["load_seconds"] = round(time.monotonic() - started, 3)
    metrics["compressed_bytes"] = sum(int(layer["size"]) for layer in state["layers"])
    metrics["total_seconds"] = round(float(metrics.get("download_seconds") or 0) + metrics["load_seconds"], 3)
    (directory / "metrics.json").write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n")
    print(f"Loaded the verified image in {metrics['load_seconds']:.1f}s; "
          f"parallel retrieval total {metrics['total_seconds']:.1f}s")
    return 0


def main(argv):
    if len(argv) < 3:
        print("usage: fast_pull.py download IMAGE DIRECTORY | fast_pull.py load DIRECTORY TAG", file=sys.stderr)
        return 2
    try:
        if argv[1] == "download" and len(argv) == 4:
            return download(argv[2], Path(argv[3]))
        if argv[1] == "load" and len(argv) == 4:
            return load(Path(argv[2]), argv[3])
    except (PullUnsupported, OSError, json.JSONDecodeError, KeyError, urllib.error.URLError) as error:
        print(f"parallel retrieval unavailable: {error}", file=sys.stderr)
        return 3
    print("usage: fast_pull.py download IMAGE DIRECTORY | fast_pull.py load DIRECTORY TAG", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
