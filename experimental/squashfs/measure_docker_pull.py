#!/usr/bin/env python3
"""Measure Docker Engine pull phases through the streaming images/create API."""

import argparse
import base64
import http.client
import json
import socket
import time
import urllib.parse
from pathlib import Path


class UnixHTTPConnection(http.client.HTTPConnection):
    def __init__(self, socket_path="/var/run/docker.sock"):
        super().__init__("localhost")
        self.socket_path = socket_path

    def connect(self):
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.sock.connect(self.socket_path)


def registry_auth():
    import os
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        return None
    payload = json.dumps({"username": username, "password": password, "serveraddress": "ghcr.io"}).encode()
    return base64.urlsafe_b64encode(payload).decode()


def union_length(intervals):
    total = 0.0
    end = None
    start = None
    for left, right in sorted(intervals):
        if start is None:
            start, end = left, right
        elif left <= end:
            end = max(end, right)
        else:
            total += end - start
            start, end = left, right
    if start is not None:
        total += end - start
    return round(total, 3)


def overlap_length(left_intervals, right_intervals):
    events = []
    for left, right in left_intervals:
        events += [(left, 1, 0), (right, -1, 0)]
    for left, right in right_intervals:
        events += [(left, 0, 1), (right, 0, -1)]
    events.sort()
    a = b = 0
    last = None
    total = 0.0
    for when, da, db in events:
        if last is not None and a and b:
            total += when - last
        a += da
        b += db
        last = when
    return round(total, 3)


class PullTracker:
    """Turn Docker pull events into per-layer transfer/verify/extract intervals."""

    def __init__(self, started):
        self.started = started
        self.layers = {}
        self.events = []

    def layer(self, layer_id):
        return self.layers.setdefault(layer_id, {"download": [], "verify": [], "extract": [], "open": {}})

    def close(self, layer, phase, when):
        opened = layer["open"].pop(phase, None)
        if opened is not None and when > opened:
            layer[phase].append((opened, when))

    def close_all(self, layer, when):
        for phase in ("download", "verify", "extract"):
            self.close(layer, phase, when)

    def open_phase(self, layer, phase, when):
        if phase not in layer["open"]:
            layer["open"][phase] = when

    def event(self, event, when):
        self.events.append({"time": round(when - self.started, 3), "id": event.get("id"), "status": event.get("status")})
        layer_id = event.get("id")
        status = event.get("status") or ""
        if not layer_id:
            return
        layer = self.layer(layer_id)
        if status == "Pulling fs layer":
            # containerd-backed engines often emit only Download complete for a
            # small layer. Treat the fs-layer announcement as the start of its
            # transfer window; if detailed Downloading events are present they
            # refine the same open interval rather than discarding it.
            self.open_phase(layer, "download", when)
        elif status == "Downloading":
            self.open_phase(layer, "download", when)
        elif status == "Verifying checksum":
            self.close(layer, "download", when)
            self.open_phase(layer, "verify", when)
        elif status == "Download complete":
            self.close(layer, "download", when)
            self.close(layer, "verify", when)
        elif status == "Extracting":
            self.close(layer, "download", when)
            self.close(layer, "verify", when)
            self.open_phase(layer, "extract", when)
        elif status in ("Pull complete", "Already exists"):
            self.close_all(layer, when)

    def finish(self, ended):
        for layer in self.layers.values():
            self.close_all(layer, ended)
        download = [interval for layer in self.layers.values() for interval in layer["download"]]
        verify = [interval for layer in self.layers.values() for interval in layer["verify"]]
        extract = [interval for layer in self.layers.values() for interval in layer["extract"]]
        download_ends = [right for _, right in download]
        extract_ends = [right for _, right in extract]
        total = round(ended - self.started, 3)
        return {
            "total_seconds": total,
            "download_union_seconds": union_length(download),
            "verify_union_seconds": union_length(verify),
            "extract_union_seconds": union_length(extract),
            "download_extract_overlap_seconds": overlap_length(download, extract),
            "tail_after_last_download_seconds": round(ended - max(download_ends), 3) if download_ends else None,
            "tail_after_last_extract_seconds": round(ended - max(extract_ends), 3) if extract_ends else None,
            "layer_count": sum(1 for layer in self.layers.values() if layer["download"] or layer["extract"]),
            "layers": {
                layer_id: {
                    "download_seconds": union_length(layer["download"]),
                    "verify_seconds": union_length(layer["verify"]),
                    "extract_seconds": union_length(layer["extract"]),
                }
                for layer_id, layer in sorted(self.layers.items())
            },
            "events": self.events[-200:],
        }


def pull_events(image):
    connection = UnixHTTPConnection()
    query = urllib.parse.urlencode({"fromImage": image})
    headers = {}
    auth = registry_auth()
    if auth:
        headers["X-Registry-Auth"] = auth
    connection.request("POST", f"/images/create?{query}", headers=headers)
    response = connection.getresponse()
    if response.status not in (200, 201):
        body = response.read().decode(errors="replace")
        raise RuntimeError(f"Docker image pull API returned {response.status}: {body}")
    started = time.perf_counter()
    tracker = PullTracker(started)
    while True:
        line = response.readline()
        if not line:
            break
        when = time.perf_counter()
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "error" in event:
            raise RuntimeError(event["error"])
        tracker.event(event, when)
    ended = time.perf_counter()
    connection.close()
    return tracker.finish(ended)


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--image", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        report = pull_events(args.image)
    except Exception as error:
        print(f"measure_docker_pull: {error}")
        return 1
    report["schema"] = "proofci-docker-pull-phases-v1"
    report["image"] = args.image
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in (
        "total_seconds", "download_union_seconds", "verify_union_seconds", "extract_union_seconds",
        "download_extract_overlap_seconds", "tail_after_last_download_seconds", "layer_count")}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
