#!/usr/bin/env python3
"""Push the experimental lazyfs blobs as an immutable OCI manifest.

This is artifact-publication tooling only. The security root consumed by the
runner is the separately attested filesystem manifest; this script merely makes
the content-addressed blobs available for ranged reads.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import urllib.parse
import urllib.request

OCI_MANIFEST = "application/vnd.oci.image.manifest.v1+json"
OCI_LAYER = "application/vnd.oci.image.layer.v1.tar"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(8 << 20), b""):
            h.update(block)
    return h.hexdigest()


def registry_token(repo, username, password):
    scope = f"repository:{repo}:pull,push"
    url = "https://ghcr.io/token?" + urllib.parse.urlencode({"scope": scope})
    request = urllib.request.Request(url)
    import base64
    request.add_header("Authorization", "Basic " + base64.b64encode(f"{username}:{password}".encode()).decode())
    with urllib.request.urlopen(request, timeout=30) as response:
        token = json.load(response).get("token")
    if not token:
        raise RuntimeError("GHCR returned no token")
    return token


def request(method, url, token, data_path=None, headers=None, expected=(200, 201, 202)):
    with tempfile.NamedTemporaryFile(delete=False) as body, tempfile.NamedTemporaryFile(delete=False) as header_file:
        body_path, header_path = body.name, header_file.name
    try:
        command = ["curl", "-sS", "-X", method, "-o", body_path, "-D", header_path,
                   "-H", f"Authorization: Bearer {token}"]
        for key, value in (headers or {}).items():
            command += ["-H", f"{key}: {value}"]
        if data_path is not None:
            command += ["-T", data_path]
        command.append(url)
        result = subprocess.run(command, text=True, capture_output=True)
        if result.returncode != 0:
            raise RuntimeError(f"curl failed for {url}: {result.stderr.strip()}")
        header_text = open(header_path, errors="replace").read()
        blocks = [block for block in header_text.split("\r\n\r\n") if block.startswith("HTTP/")]
        if not blocks:
            blocks = [block for block in header_text.split("\n\n") if block.startswith("HTTP/")]
        if not blocks:
            raise RuntimeError(f"no HTTP status for {url}: {header_text[:200]}")
        final = blocks[-1]
        lines = final.splitlines()
        try:
            status = int(lines[0].split()[1])
        except (IndexError, ValueError):
            raise RuntimeError(f"no HTTP status for {url}: {header_text[:200]}")
        if status not in expected:
            body_text = open(body_path, errors="replace").read()[:1000]
            raise RuntimeError(f"{method} {url} returned {status}: {body_text}")
        response_headers = {}
        for line in lines[1:]:
            if ":" in line:
                key, value = line.split(":", 1)
                response_headers[key.strip().lower()] = value.strip()
        return status, response_headers, body_path
    finally:
        try:
            os.unlink(header_path)
        except OSError:
            pass


def upload_blob(repo, token, path, digest):
    start = f"https://ghcr.io/v2/{repo}/blobs/uploads/"
    status, headers, body_path = request("POST", start, token, expected=(202,))
    os.unlink(body_path)
    location = headers.get("location")
    if not location:
        raise RuntimeError("registry blob upload did not return a location")
    if location.startswith("/"):
        location = "https://ghcr.io" + location
    separator = "&" if "?" in location else "?"
    upload_url = location + separator + "digest=sha256:" + digest
    status, _, body_path = request("PUT", upload_url, token, data_path=path,
                                   headers={"Content-Type": "application/octet-stream"}, expected=(201,))
    os.unlink(body_path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--file", action="append", required=True, help="title=path")
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        raise SystemExit("GHCR_USER/GITHUB_ACTOR and GHCR_TOKEN/GITHUB_TOKEN are required")
    token = registry_token(args.repo, username, password)

    config_path = tempfile.mktemp()
    with open(config_path, "wb") as handle:
        handle.write(b"{}")
    config_digest = sha256_file(config_path)
    upload_blob(args.repo, token, config_path, config_digest)
    os.unlink(config_path)

    layers = []
    for spec in args.file:
        title, path = spec.split("=", 1)
        digest = sha256_file(path)
        upload_blob(args.repo, token, path, digest)
        layers.append({
            "mediaType": OCI_LAYER,
            "digest": "sha256:" + digest,
            "size": os.path.getsize(path),
            "annotations": {"org.opencontainers.image.title": title},
        })
        print(f"pushed {title} sha256:{digest} bytes={os.path.getsize(path)}")

    manifest = {
        "schemaVersion": 2,
        "mediaType": OCI_MANIFEST,
        "config": {
            "mediaType": "application/vnd.oci.image.config.v1+json",
            "digest": "sha256:" + config_digest,
            "size": 2,
        },
        "layers": layers,
    }
    encoded = json.dumps(manifest, separators=(",", ":")).encode()
    manifest_path = tempfile.mktemp()
    with open(manifest_path, "wb") as handle:
        handle.write(encoded)
    url = f"https://ghcr.io/v2/{args.repo}/manifests/{args.tag}"
    status, _, body_path = request("PUT", url, token, data_path=manifest_path,
                                   headers={"Content-Type": OCI_MANIFEST}, expected=(201, 202))
    os.unlink(body_path)
    digest = hashlib.sha256(encoded).hexdigest()
    with open(args.out, "w") as handle:
        json.dump({"reference": f"ghcr.io/{args.repo}@sha256:{digest}", "digest": "sha256:" + digest,
                   "tag": args.tag, "layers": layers}, handle, indent=2)
        handle.write("\n")
    print(f"artifact ghcr.io/{args.repo}@sha256:{digest}")
    os.unlink(manifest_path)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"push_oci: {error}", file=sys.stderr)
        sys.exit(1)
