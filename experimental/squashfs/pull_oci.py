#!/usr/bin/env python3
"""Pull the title-addressed experimental OCI artifact and validate every digest."""

import argparse
import base64
import concurrent.futures
import hashlib
import http.client
import json
import os
import re
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
from pathlib import Path

OCI_MANIFEST = "application/vnd.oci.image.manifest.v1+json"


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def parse_reference(reference):
    match = re.fullmatch(r"ghcr\.io/([A-Za-z0-9._/-]+)@(sha256:[0-9a-f]{64})", reference)
    if not match:
        raise ValueError(f"expected ghcr.io/owner/repo@sha256:<64 hex>, got {reference}")
    return match.group(1), match.group(2)


def registry_token(repo, username, password):
    scope = f"repository:{repo}:pull"
    url = "https://ghcr.io/token?" + urllib.parse.urlencode({"scope": scope})
    request = urllib.request.Request(url)
    request.add_header("Authorization", "Basic " + base64.b64encode(f"{username}:{password}".encode()).decode())
    with urllib.request.urlopen(request, timeout=30) as response:
        token = json.load(response).get("token")
    if not token:
        raise RuntimeError("GHCR returned no pull token")
    return token


def curl_json(url, token, accept):
    command = ["curl", "-fsSL", "-H", f"Authorization: Bearer {token}", "-H", f"Accept: {accept}", url]
    result = subprocess.run(command, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError(f"curl failed for {url}: {result.stderr.decode(errors='replace')[:500]}")
    return result.stdout


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(4 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def range_slices(size, parts):
    if parts <= 1 or size <= 0:
        return [(0, size - 1)] if size else []
    length = (size + parts - 1) // parts
    slices = []
    for start in range(0, size, length):
        slices.append((start, min(size, start + length) - 1))
    return slices


def open_range(url, token, start, end):
    current = url
    for _ in range(8):
        parsed = urllib.parse.urlsplit(current)
        if parsed.scheme not in ("http", "https"):
            raise RuntimeError(f"unsupported blob redirect scheme {parsed.scheme}")
        connection_cls = http.client.HTTPSConnection if parsed.scheme == "https" else http.client.HTTPConnection
        connection = connection_cls(parsed.netloc, timeout=60)
        target = parsed.path + (("?" + parsed.query) if parsed.query else "")
        headers = {"Range": f"bytes={start}-{end}"}
        if parsed.netloc == "ghcr.io":
            headers["Authorization"] = f"Bearer {token}"
        connection.request("GET", target, headers=headers)
        response = connection.getresponse()
        if response.status in (301, 302, 303, 307, 308):
            location = response.getheader("Location")
            response.read()
            connection.close()
            if not location:
                raise RuntimeError("blob redirect had no location")
            current = urllib.parse.urljoin(current, location)
            continue
        if response.status != 206:
            body = response.read().decode(errors="replace")[:300]
            connection.close()
            raise RuntimeError(f"range GET bytes={start}-{end} returned {response.status}: {body}")
        expected = f"bytes {start}-{end}/"
        actual = response.getheader("Content-Range", "")
        if not actual.startswith(expected):
            connection.close()
            raise RuntimeError(f"unexpected Content-Range {actual!r} for bytes={start}-{end}")
        return connection, response
    raise RuntimeError("too many blob redirects")


class RangeWriteProgress:
    """Track contiguous bytes durably written by ordered parallel range writers."""

    def __init__(self, slices, size):
        self.slices = slices
        self.size = size
        self.written_until = [start for start, _end in slices]
        self.condition = threading.Condition()
        self.error = None

    def advance(self, index, written_until):
        with self.condition:
            self.written_until[index] = written_until
            self.condition.notify_all()

    def fail(self, error):
        with self.condition:
            self.error = error
            self.condition.notify_all()

    def contiguous_limit_locked(self):
        limit = self.written_until[0] if self.written_until else self.size
        for index in range(1, len(self.slices)):
            start, _end = self.slices[index]
            if limit < start:
                break
            limit = max(limit, self.written_until[index])
        return min(limit, self.size)

    def wait_for_limit(self, offset):
        with self.condition:
            while self.error is None:
                limit = self.contiguous_limit_locked()
                if limit > offset or limit >= self.size:
                    return limit
                self.condition.wait()
            raise RuntimeError(f"parallel blob writer failed before digest validation: {self.error}")


def hash_file_progressive(path, size, progress):
    digest = hashlib.sha256()
    fd = os.open(path, os.O_RDONLY)
    try:
        offset = 0
        while offset < size:
            limit = progress.wait_for_limit(offset)
            count = min(4 << 20, limit - offset)
            block = os.pread(fd, count, offset)
            if not block:
                raise RuntimeError("progressive digest reader reached EOF early")
            digest.update(block)
            offset += len(block)
    finally:
        os.close(fd)
    return digest.hexdigest()


def download_range(url, token, start, end, fd, progress=None, progress_index=None):
    # Retry by resuming at the first unwritten byte. Restarting a range would
    # rewrite bytes that the progressive validator may already have consumed.
    offset = start
    written = 0
    for attempt in range(3):
        connection = None
        try:
            connection, response = open_range(url, token, offset, end)
            while offset <= end:
                block = response.read(min(4 << 20, end + 1 - offset))
                if not block:
                    break
                view = memoryview(block)
                while view:
                    count = os.pwrite(fd, view, offset)
                    if count <= 0:
                        raise RuntimeError(f"could not write blob range at offset {offset}")
                    view = view[count:]
                    offset += count
                    written += count
                    if progress is not None:
                        progress.advance(progress_index, offset)
            if offset != end + 1:
                raise RuntimeError(f"short range bytes={start}-{end}: got {written}")
            return written
        except Exception:
            if attempt == 2:
                raise
        finally:
            if connection is not None:
                connection.close()
    raise AssertionError("unreachable")


def stream_blob_parallel(url, token, expected_digest, destination, expected_size, parts):
    started = time.perf_counter()
    fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    try:
        os.ftruncate(fd, expected_size)
        slices = range_slices(expected_size, parts)
        progress = RangeWriteProgress(slices, expected_size)
        digest_result = {}
        def hash_worker():
            try:
                digest_result["digest"] = hash_file_progressive(destination, expected_size, progress)
            except Exception as error:
                digest_result["error"] = error
        hasher = threading.Thread(target=hash_worker, daemon=True)
        hasher.start()
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(slices)) as executor:
                futures = [executor.submit(download_range, url, token, start, end, fd, progress, index)
                           for index, (start, end) in enumerate(slices)]
                written = sum(future.result() for future in futures)
        except Exception as error:
            progress.fail(error)
            hasher.join()
            raise
        network_done = time.perf_counter()
        hasher.join()
        if "error" in digest_result:
            raise digest_result["error"]
        if written != expected_size:
            raise RuntimeError(f"parallel blob size mismatch: expected {expected_size}, got {written}")
    finally:
        os.close(fd)
    actual = digest_result.get("digest")
    if actual is None:
        raise RuntimeError("progressive digest validation did not produce a digest")
    if "sha256:" + actual != expected_digest:
        destination.unlink(missing_ok=True)
        raise RuntimeError(f"blob digest mismatch for {destination.name}: expected {expected_digest}, got sha256:{actual}")
    return actual, expected_size, round(network_done - started, 3), round(time.perf_counter() - network_done, 3), len(slices)


def stream_blob(url, token, expected_digest, destination):
    command = ["curl", "-fsSL", "-H", f"Authorization: Bearer {token}", url]
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
        assert process.stdout is not None
        digest = hashlib.sha256()
        written = 0
        with open(destination, "wb") as handle:
            while True:
                block = process.stdout.read(4 << 20)
                if not block:
                    break
                digest.update(block)
                handle.write(block)
                written += len(block)
        stderr = process.stderr.read().decode(errors="replace") if process.stderr else ""
        status = process.wait()
    if status != 0:
        destination.unlink(missing_ok=True)
        raise RuntimeError(f"blob download failed: {stderr[:500]}")
    actual = digest.hexdigest()
    if "sha256:" + actual != expected_digest:
        destination.unlink(missing_ok=True)
        raise RuntimeError(f"blob digest mismatch for {destination.name}: expected {expected_digest}, got sha256:{actual}")
    return actual, written


def range_part_count():
    try:
        return max(1, min(32, int(os.environ.get("PROOFCI_OCI_RANGE_PARTS", "12"))))
    except ValueError:
        return 12


def download_blob(url, token, expected_digest, destination, expected_size):
    """Download to a temporary sibling and publish only a digest-valid blob."""
    temporary = destination.with_name(f"{destination.name}.tmp-{os.getpid()}")
    temporary.unlink(missing_ok=True)
    try:
        if expected_size >= 64 * 1024 * 1024:
            actual, written, download_seconds, hash_seconds, part_count = stream_blob_parallel(
                url, token, expected_digest, temporary, expected_size, range_part_count())
            details = {"range_parts": part_count, "download_seconds": download_seconds,
                       "hash_seconds": hash_seconds, "method": "parallel-ranges"}
        else:
            actual, written = stream_blob(url, token, expected_digest, temporary)
            details = {"method": "single-stream"}
        if written != expected_size:
            raise RuntimeError(f"blob size mismatch for {destination.name}: expected {expected_size}, got {written}")
        os.replace(temporary, destination)
    except Exception:
        temporary.unlink(missing_ok=True)
        raise
    return actual, written, details


def cache_path(cache_dir, digest, title):
    if cache_dir is None:
        return None
    return cache_dir / f"{digest.removeprefix('sha256:')}-{safe_title(title)}"


def fetch_blob(url, token, expected_digest, title, outdir, expected_size, cache_dir=None):
    destination = outdir / title
    if cache_dir is not None:
        cache_dir.mkdir(parents=True, exist_ok=True)
    cached = cache_path(cache_dir, expected_digest, title)
    if cached is not None:
        destination = cached
    cache_state = "disabled" if cached is None else "miss"
    actual = valid_cached_blob(destination, expected_digest, expected_size) if cached is not None else None
    if actual is not None:
        return actual, expected_size, {"method": "cache-hit", "cache": "hit"}, destination
    if cached is not None and destination.exists():
        cache_state = "refresh"
        destination.unlink()
    actual, written, details = download_blob(url, token, expected_digest, destination, expected_size)
    if written != expected_size:
        destination.unlink(missing_ok=True)
        raise RuntimeError(f"blob size mismatch for {title}: expected {expected_size}, got {written}")
    details["cache"] = cache_state
    return actual, written, details, destination


def valid_cached_blob(path, expected_digest, expected_size):
    try:
        if not path.is_file() or path.stat().st_size != expected_size:
            return None
    except OSError:
        return None
    actual = sha256_file(path)
    return actual if "sha256:" + actual == expected_digest else None


def safe_title(title):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}", title):
        raise ValueError(f"unsafe artifact layer title {title!r}")
    return title


def pull_artifact(reference, outdir, username, password, layer_callback=None, cache_dir=None, large_layer_dir=None):
    outdir.mkdir(parents=True, exist_ok=True)
    if cache_dir is not None:
        cache_dir.mkdir(parents=True, exist_ok=True)
    repo, manifest_digest = parse_reference(reference)
    token = registry_token(repo, username, password)
    manifest_url = f"https://ghcr.io/v2/{repo}/manifests/{manifest_digest}"
    started = time.perf_counter()
    raw = curl_json(manifest_url, token, OCI_MANIFEST)
    manifest_seconds = time.perf_counter() - started
    actual_manifest = "sha256:" + sha256_bytes(raw)
    if actual_manifest != manifest_digest:
        raise RuntimeError(f"manifest digest mismatch: expected {manifest_digest}, got {actual_manifest}")
    manifest = json.loads(raw)
    if manifest.get("mediaType") != OCI_MANIFEST:
        raise RuntimeError(f"unexpected artifact mediaType {manifest.get('mediaType')}")
    files = {}
    layers = []
    for layer in manifest.get("layers", []):
        title = safe_title((layer.get("annotations") or {}).get("org.opencontainers.image.title", ""))
        digest = layer.get("digest", "")
        if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
            raise RuntimeError(f"invalid layer digest for {title}")
        destination = outdir / title
        expected_size = layer.get("size")
        if not isinstance(expected_size, int) or expected_size < 0:
            raise RuntimeError(f"invalid layer size for {title}")
        layer_outdir = outdir
        if title in ("proofci-opt.squashfs", "proofci-runner.squashfs") and large_layer_dir is not None:
            selected = large_layer_dir(expected_size)
            if selected is not None:
                layer_outdir = Path(selected)
                layer_outdir.mkdir(parents=True, exist_ok=True)
        started = time.perf_counter()
        actual, written, details, destination = fetch_blob(
            f"https://ghcr.io/v2/{repo}/blobs/{digest}", token, digest, title, layer_outdir, expected_size, cache_dir)
        seconds = time.perf_counter() - started
        files[title] = str(destination)
        layers.append({"title": title, "digest": digest, "bytes": written, "seconds": round(seconds, 3),
                       "sha256_validated": actual, **details})
        if layer_callback is not None:
            layer_callback(title, destination)
        print(f"validated {title} bytes={written} seconds={seconds:.3f} digest={digest}")
    report = {
        "schema": "proofci-oci-artifact-pull-v1",
        "reference": reference,
        "manifest_seconds": round(manifest_seconds, 3),
        "layers": layers,
        "bytes": sum(layer["bytes"] for layer in layers),
        "transfer_seconds": round(sum(layer["seconds"] for layer in layers) + manifest_seconds, 3),
    }
    return files, report


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--reference", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args(argv)
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        print("pull_oci: GHCR_USER/GITHUB_ACTOR and GHCR_TOKEN/GITHUB_TOKEN are required", file=sys.stderr)
        return 2
    args.out.mkdir(parents=True, exist_ok=True)
    try:
        _, report = pull_artifact(args.reference, args.out, username, password)
    except Exception as error:
        print(f"pull_oci: {error}", file=sys.stderr)
        return 1
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
