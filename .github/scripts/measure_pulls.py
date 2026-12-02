"""Interleaved clean-docker pull measurements for the temporary image experiment."""

import argparse
import json
import subprocess
import time
from pathlib import Path


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, capture_output=True, **kwargs)


def compressed_size(image):
    raw = run(["docker", "buildx", "imagetools", "inspect", "--raw", image]).stdout
    manifest = json.loads(raw)
    layers = manifest.get("layers")
    if layers is None:
        raise ValueError(f"{image} is not a single-architecture image manifest")
    return sum(layer["size"] for layer in layers), len(layers)


def clean_images():
    subprocess.run(["docker", "system", "prune", "-af"], stdout=subprocess.DEVNULL,
                   stderr=subprocess.DEVNULL, check=True)


def pull(image):
    clean_images()
    start = time.perf_counter()
    run(["docker", "pull", "-q", image])
    return round(time.perf_counter() - start, 3)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--arch", required=True)
    parser.add_argument("--order", choices=("baseline-first", "candidate-first"), required=True)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--candidate", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    sizes = {}
    for kind, image in (("baseline", args.baseline), ("candidate", args.candidate)):
        size, count = compressed_size(image)
        sizes[kind] = {"reference": image, "compressed_layer_bytes": size,
                       "compressed_layer_mib": round(size / 1024 / 1024, 1), "layer_count": count}

    if args.order == "baseline-first":
        sequence = [("baseline", 1), ("candidate", 1), ("candidate", 2), ("baseline", 2)]
    else:
        sequence = [("candidate", 1), ("baseline", 1), ("baseline", 2), ("candidate", 2)]

    rows = []
    for kind, repetition in sequence:
        image = sizes[kind]["reference"]
        seconds = pull(image)
        row = {"arch": args.arch, "order": args.order, "image": kind,
               "repetition": repetition, "pull_seconds": seconds, **sizes[kind]}
        rows.append(row)
        print(f"RESULT arch={args.arch} order={args.order} image={kind} repetition={repetition} "
              f"pull_seconds={seconds} compressed_mib={row['compressed_layer_mib']}")
    report = {"schema": "proofci-pull-measurement-v1", "rows": rows}
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
