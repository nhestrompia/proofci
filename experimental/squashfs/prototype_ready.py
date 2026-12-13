#!/usr/bin/env python3
"""Verify, fetch, mount and smoke-test the disposable squashfs toolchain."""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from experiment_common import digest_reference, verify_attestation
from pull_oci import pull_artifact

COMMON_SMOKE = ("test -x /opt/lean/bin/lean && test -x /opt/lean/bin/lake && "
                "command -v nanoda_bin >/dev/null && "
                "test -f /opt/proofci/lean-runtime-cache/manifest.json && test -d /run/user")
LANGUAGE_SMOKE = {
    "rust": (COMMON_SMOKE + " && test -x /opt/cargo/bin/cargo && test -x /opt/charon/bin/charon && "
             "test -x /opt/aeneas/aeneas && test ! -e /opt/node"),
    "typescript": (COMMON_SMOKE + " && test -x /opt/node/bin/node && "
                   "test -f /opt/proofci/spike/core/.lake/build/lib/lean/Spike/Tac.olean && "
                   "test ! -e /opt/rustup && test ! -e /opt/charon"),
}
READONLY_SMOKE = "if touch /opt/.proofci-write-test 2>/dev/null; then exit 1; fi"

TMPFS_ROOT = Path("/dev/shm")
TMPFS_FREE_HEADROOM_BYTES = 256 * 1024 * 1024
TMPFS_MEMORY_HEADROOM_BYTES = 3 * 1024 * 1024 * 1024


def memory_available_bytes():
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def tmpfs_capacity_available(expected_size):
    """Return whether /dev/shm can hold this compressed transport layer safely."""
    if sys.platform != "linux" or not os.path.isdir(TMPFS_ROOT):
        return False
    try:
        free = shutil.disk_usage(TMPFS_ROOT).free
    except OSError:
        return False
    available_memory = memory_available_bytes()
    return (free >= expected_size + TMPFS_FREE_HEADROOM_BYTES
            and (available_memory is None or available_memory >= expected_size + TMPFS_MEMORY_HEADROOM_BYTES))


def path_within(path, parent):
    try:
        Path(path).resolve().relative_to(Path(parent).resolve())
        return True
    except (OSError, ValueError):
        return False


class MountError(RuntimeError):
    pass


def mount_squashfs(payload, mount_dir):
    mount_dir.mkdir(parents=True, exist_ok=True)
    first_error = None
    for options in ("ro,nosuid,nodev,threads=4", "ro,nosuid,nodev"):
        command = ["sudo", "mount", "-t", "squashfs", "-o", options, str(payload), str(mount_dir)]
        result = subprocess.run(command, text=True, capture_output=True)
        if result.returncode == 0:
            return
        error = (result.stderr or result.stdout).strip() or "mount failed"
        if first_error is not None:
            raise MountError(error)
        first_error = error
    raise MountError(first_error or "mount failed")


def unsupported_squashfs(error):
    """Whether the host kernel cannot mount squashfs at all."""
    text = str(error).lower()
    return "squashfs" in text and "unknown filesystem type" in text


def mount_options(mount_dir):
    target = str(mount_dir)
    try:
        lines = Path("/proc/mounts").read_text().splitlines()
    except OSError:
        return set()
    for line in lines:
        fields = line.split()
        if len(fields) >= 4 and fields[1] == target:
            return set(fields[3].split(","))
    return set()


def validate_root(path, arch, language, source_commit, source_index, source_image):
    root = json.loads(path.read_text())
    problems = []
    if root.get("schema") != "proofci-squashfs-root-v2":
        problems.append("schema")
    if root.get("arch") != arch:
        problems.append("arch")
    if root.get("language") != language:
        problems.append("language")
    if root.get("source_commit") != source_commit:
        problems.append("source_commit")
    if root.get("source_index") != source_index:
        problems.append("source_index")
    if root.get("source_image") != source_image:
        problems.append("source_image")
    if not re.fullmatch(r"[0-9a-f]{64}", str(root.get("squashfs_sha256", ""))):
        problems.append("squashfs_sha256")
    if root.get("squashfs_compressor") not in ("zstd", "lz4"):
        problems.append("squashfs_compressor")
    block_size = root.get("squashfs_block_size")
    if (not isinstance(block_size, int) or block_size < 4096 or block_size > 1048576
            or block_size & (block_size - 1)):
        problems.append("squashfs_block_size")
    if not digest_reference(root.get("runner_image")):
        problems.append("runner_image")
    if not isinstance(root.get("runner_compressed_bytes"), int) or root.get("runner_compressed_bytes", 0) <= 0:
        problems.append("runner_compressed_bytes")
    if "runner_squashfs_sha256" in root or "runner_squashfs_bytes" in root:
        if not re.fullmatch(r"[0-9a-f]{64}", str(root.get("runner_squashfs_sha256", ""))):
            problems.append("runner_squashfs_sha256")
        if not isinstance(root.get("runner_squashfs_bytes"), int) or root.get("runner_squashfs_bytes", 0) <= 0:
            problems.append("runner_squashfs_bytes")
    if problems:
        raise ValueError("attested root validation failed: " + ", ".join(problems))
    return root


RUNNER_MOUNT_SKIP = {"dev", "opt", "proc", "sys", "tmp"}


def runner_bind_options(runner_mount):
    if runner_mount is None:
        return []
    root = Path(runner_mount)
    options = []
    try:
        children = sorted(root.iterdir())
    except OSError:
        return []
    for child in children:
        if child.name in RUNNER_MOUNT_SKIP or child.is_symlink() or not child.is_dir():
            continue
        options += ["-v", f"{child}:/{child.name}:ro"]
    return options


def smoke(image, language, opt_mount=None, runner_mount=None):
    command = ["docker", "run", "--rm", "--network", "none"]
    script = LANGUAGE_SMOKE[language]
    if opt_mount is not None:
        command += ["--user", "0:0", "-v", f"{opt_mount}:/opt:ro", *runner_bind_options(runner_mount)]
        script += " && " + READONLY_SMOKE
    command += ["--entrypoint", "/bin/sh", image, "-c", script]
    subprocess.run(command, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def start_kernel_preheat():
    """Begin loading the kernel modules needed for a first squashfs loop mount.

    The module load is host setup only. It does not trust or execute artifact
    bytes, and failure is intentionally non-fatal because the real mount below
    remains the authority on whether squashfs is available.
    """
    if sys.platform != "linux":
        return None
    try:
        return subprocess.Popen([
            "sudo", "sh", "-c", "modprobe loop 2>/dev/null || true; modprobe squashfs 2>/dev/null || true",
        ], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except OSError:
        return None


def start_runner_pull(image):
    if os.environ.get("PROOFCI_FAST_RUNNER_IMPORT") == "1":
        helper = Path(__file__).with_name("fast_runner_import.py")
        work = Path(tempfile.mkdtemp(prefix="proofci-fast-runner-"))
        command = [sys.executable, str(helper), "--reference", image, "--work", str(work)]
        report = os.environ.get("PROOFCI_FAST_RUNNER_REPORT")
        if report:
            command += ["--report", report]
        return subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL)
    return subprocess.Popen(["docker", "pull", "-q", image],
                            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL)


def stop_runner_pull(process):
    if process is None or process.poll() is not None:
        return
    process.terminate()
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()


def fdatasync_file(path, errors):
    """Flush a freshly written backing file without blocking network verification."""
    try:
        with open(path, "rb", buffering=0) as handle:
            if hasattr(os, "fdatasync"):
                os.fdatasync(handle.fileno())
            else:
                os.fsync(handle.fileno())
    except OSError as error:
        errors.append(error)


def measure_ready(args):
    total_start = time.perf_counter()
    timings = {}

    kernel_preheat = start_kernel_preheat()
    timings["kernel_preheat_started_at"] = 0.0 if kernel_preheat is not None else None

    work = args.work
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    artifact_dir = work / "artifact"
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")

    # Artifact bytes are inert transport input until the attested root has been
    # checked. Even the runner reference is used only for a digest-pinned docker
    # pull before that check: nothing is mounted or run until root validation,
    # artifact provenance and production-image provenance have all succeeded.
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
        def production_identity():
            timings["production_started_at"] = round(time.perf_counter() - total_start, 3)
            started = time.perf_counter()
            verify_attestation(f"oci://{args.production_repository}@{args.source_index}", args.signer_repo,
                               args.production_signer_workflow, "refs/heads/main", args.source_commit,
                               getattr(args, "trusted_root", None))
            timings["production_attestation_seconds"] = round(time.perf_counter() - started, 3)
            return args.source_index, args.source_image

        production_future = executor.submit(production_identity)
        runner_future = None

        def verify_root_and_pull_runner(root_path):
            # The digest-shaped runner reference in the unverified root may be
            # used only as inert transport input. Pulling bytes does not execute
            # them; every use remains gated by the root attestation, exact root
            # validation and the production-image attestation below. If either
            # verification fails the speculative pull is terminated immediately.
            runner_pull = None
            try:
                unverified = json.loads(Path(root_path).read_text())
                candidate = unverified.get("runner_image")
                if digest_reference(candidate):
                    timings["runner_image_pull_started_at"] = round(time.perf_counter() - total_start, 3)
                    pull_started = time.perf_counter()
                    runner_pull = start_runner_pull(candidate)
            except (OSError, json.JSONDecodeError):
                pass
            timings["artifact_attestation_started_at"] = round(time.perf_counter() - total_start, 3)
            started = time.perf_counter()
            try:
                verify_attestation(str(root_path), args.signer_repo, args.experiment_signer_workflow,
                                   args.experiment_source_ref, args.experiment_source_digest,
                                   getattr(args, "trusted_root", None))
                timings["artifact_attestation_seconds"] = round(time.perf_counter() - started, 3)
                root = validate_root(root_path, args.arch, args.language, args.source_commit,
                                     args.source_index, args.source_image)
            except Exception:
                stop_runner_pull(runner_pull)
                raise
            if runner_pull is None:
                timings["runner_image_pull_started_at"] = round(time.perf_counter() - total_start, 3)
                pull_started = time.perf_counter()
                try:
                    runner_pull = start_runner_pull(root["runner_image"])
                except OSError as error:
                    raise RuntimeError(f"could not start runner image pull: {error}") from error
            return root, runner_pull, pull_started

        def layer_ready(title, path):
            nonlocal runner_future
            if title == "root.json" and runner_future is None:
                runner_future = executor.submit(verify_root_and_pull_runner, Path(path))

        transport_dir = None

        def large_layer_directory(expected_size):
            nonlocal transport_dir
            if not tmpfs_capacity_available(expected_size):
                return None
            if transport_dir is None:
                transport_dir = Path(tempfile.mkdtemp(prefix="proofci-squashfs-", dir=TMPFS_ROOT))
            return transport_dir

        started = time.perf_counter()
        try:
            files, artifact_pull = pull_artifact(args.artifact, artifact_dir, username, password,
                                                 layer_callback=layer_ready, cache_dir=args.cache_dir,
                                                 large_layer_dir=large_layer_directory)
        except Exception:
            if transport_dir is not None:
                shutil.rmtree(transport_dir, ignore_errors=True)
            raise
        timings["artifact_fetch_validate_seconds"] = round(time.perf_counter() - started, 3)
        sync_errors = []
        sync_thread = None
        sync_paths = []
        for title in ("proofci-opt.squashfs", "proofci-runner.squashfs"):
            downloaded = files.get(title)
            if downloaded and not (transport_dir is not None and path_within(downloaded, transport_dir)):
                sync_paths.append(Path(downloaded))

        def sync_payloads():
            for path in sync_paths:
                fdatasync_file(path, sync_errors)

        if sync_paths:
            sync_thread = threading.Thread(target=sync_payloads, daemon=True)
            sync_thread.start()
        if runner_future is None:
            if transport_dir is not None:
                shutil.rmtree(transport_dir, ignore_errors=True)
            raise ValueError("the artifact did not contain a root.json layer")
        try:
            root, runner_pull, runner_pull_started = runner_future.result()
        except Exception:
            if transport_dir is not None:
                shutil.rmtree(transport_dir, ignore_errors=True)
            raise
        try:
            index_digest, source_image = production_future.result()
        except Exception:
            stop_runner_pull(runner_pull)
            if transport_dir is not None:
                shutil.rmtree(transport_dir, ignore_errors=True)
            raise
        (work / "source-verification.json").write_text(json.dumps({
            "schema": "proofci-squashfs-source-verification-v1",
            "source_commit": args.source_commit,
            "source_index": index_digest,
            "source_image": source_image,
            "production_repository": args.production_repository,
            "production_signer_workflow": args.production_signer_workflow,
        }, indent=2, sort_keys=True) + "\n")
        timings["fetch_verify_prepare_seconds"] = round(time.perf_counter() - total_start, 3)

    layer_digests = {layer["title"]: layer["digest"] for layer in artifact_pull["layers"]}
    if layer_digests.get("proofci-opt.squashfs") != "sha256:" + root["squashfs_sha256"]:
        raise ValueError("the downloaded squashfs digest does not match the attested root")
    squashfs_layer = next(layer for layer in artifact_pull["layers"] if layer["title"] == "proofci-opt.squashfs")
    if int(root["squashfs_bytes"]) != squashfs_layer["bytes"]:
        raise ValueError("the downloaded squashfs size does not match the attested root")
    runner_squashfs = None
    if "runner_squashfs_sha256" in root:
        if "proofci-runner.squashfs" not in files:
            raise ValueError("the artifact did not contain the attested runner squashfs")
        if layer_digests.get("proofci-runner.squashfs") != "sha256:" + root["runner_squashfs_sha256"]:
            raise ValueError("the downloaded runner squashfs digest does not match the attested root")
        runner_layer = next(layer for layer in artifact_pull["layers"] if layer["title"] == "proofci-runner.squashfs")
        if int(root["runner_squashfs_bytes"]) != runner_layer["bytes"]:
            raise ValueError("the downloaded runner squashfs size does not match the attested root")
        runner_squashfs = Path(files["proofci-runner.squashfs"])

    squashfs = Path(files["proofci-opt.squashfs"])
    mount_dir = work / "mount"
    mode = "squashfs"
    fallback = None
    options = set()
    started = time.perf_counter()
    if sync_thread is not None:
        sync_thread.join()
    timings["payload_sync_wait_seconds"] = round(time.perf_counter() - started, 3)
    if sync_errors:
        raise MountError(f"could not flush the squashfs backing file: {sync_errors[0]}")
    runner_mount = None
    started = time.perf_counter()
    if kernel_preheat is not None:
        preheat_wait_started = time.perf_counter()
        kernel_preheat.wait()
        timings["kernel_preheat_wait_seconds"] = round(time.perf_counter() - preheat_wait_started, 3)
        started = time.perf_counter()
    try:
        mount_squashfs(squashfs, mount_dir)
        timings["mount_seconds"] = round(time.perf_counter() - started, 3)
        options = mount_options(mount_dir)
        if not {"ro", "nosuid", "nodev"}.issubset(options):
            raise RuntimeError("the squashfs mount lost its read-only nosuid nodev options")
        image = root["runner_image"]
        opt_mount = str(mount_dir)
        runner_mount = None
        if runner_squashfs is not None:
            runner_mount_dir = work / "runner-mount"
            mount_squashfs(runner_squashfs, runner_mount_dir)
            runner_options = mount_options(runner_mount_dir)
            if not {"ro", "nosuid", "nodev"}.issubset(runner_options):
                raise RuntimeError("the runner squashfs mount lost its read-only nosuid nodev options")
            runner_mount = str(runner_mount_dir)
    except MountError as error:
        timings["mount_seconds"] = round(time.perf_counter() - started, 3)
        if not unsupported_squashfs(error):
            raise
        fallback = str(error)
        mode = "fallback-signed-docker-pull"
        image = source_image
        opt_mount = None
        stop_runner_pull(runner_pull)
        runner_pull = None
        started = time.perf_counter()
        subprocess.run(["docker", "pull", "-q", image], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        timings["fallback_signed_image_pull_seconds"] = round(time.perf_counter() - started, 3)

    if opt_mount is None and transport_dir is not None:
        shutil.rmtree(transport_dir, ignore_errors=True)
        transport_dir = None

    state = {
        "mode": mode,
        "image": image,
        "opt_mount": opt_mount,
        "runner_mount": runner_mount if opt_mount else None,
        "mount_dir": str(mount_dir) if opt_mount else None,
        "transport_dir": str(transport_dir) if transport_dir is not None and opt_mount else None,
        "work": str(work),
        "warm_hot_files": None,
    }
    (work / "state.json").write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")

    warm_hot_files = None
    if opt_mount is not None and getattr(args, "warm_workers", 2) > 0:
        warm_report = work / "warm-hot-files.json"
        warm_process = subprocess.Popen([
            sys.executable, str(Path(__file__).with_name("warm_mount.py")),
            "--mount", str(mount_dir), "--report", str(warm_report), "--workers", str(getattr(args, "warm_workers", 2)),
        ], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        warm_hot_files = {"pid": warm_process.pid, "report": str(warm_report), "mount": str(mount_dir),
                          "workers": getattr(args, "warm_workers", 2)}
    if runner_pull is not None:
        runner_wait_started = time.perf_counter()
        if runner_pull.wait() != 0:
            if warm_hot_files is not None:
                try:
                    os.killpg(warm_hot_files["pid"], signal.SIGTERM)
                except OSError:
                    pass
            if opt_mount is not None:
                subprocess.run(["sudo", "umount", str(mount_dir)], stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL)
            if transport_dir is not None:
                shutil.rmtree(transport_dir, ignore_errors=True)
            raise RuntimeError("runner image pull failed")
        timings["runner_image_pull_wait_seconds"] = round(time.perf_counter() - runner_wait_started, 3)
        timings["runner_image_pull_seconds"] = round(time.perf_counter() - runner_pull_started, 3)

    timings["smoke_seconds"] = 0.0
    if not getattr(args, "skip_smoke", False):
        smoke_started = time.perf_counter()
        if opt_mount is not None:
            smoke(image, args.language, opt_mount, runner_mount)
        else:
            smoke(image, args.language)
        timings["smoke_seconds"] = round(time.perf_counter() - smoke_started, 3)

    ready_seconds = time.perf_counter() - total_start
    state["warm_hot_files"] = warm_hot_files
    state_path = work / "state.json"
    state_path.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    return {
        "schema": "proofci-squashfs-ready-v2",
        "mode": mode,
        "fallback": fallback,
        "arch": args.arch,
        "language": args.language,
        "artifact": args.artifact,
        "source_commit": args.source_commit,
        "source_index": index_digest,
        "source_image": source_image,
        "runner_image": root["runner_image"],
        "runner_compressed_bytes": root["runner_compressed_bytes"],
        "runner_squashfs_bytes": root.get("runner_squashfs_bytes"),
        "squashfs_bytes": root["squashfs_bytes"],
        "squashfs_mib": round(root["squashfs_bytes"] / 1024 / 1024, 1),
        "payload_uncompressed_bytes": root["payload_uncompressed_bytes"],
        "payload_files": root["payload_files"],
        "artifact_pull": artifact_pull,
        "mount_options": sorted(options),
        "readonly_smoke": opt_mount is not None,
        "timings": timings,
        "ready_seconds": round(ready_seconds, 3),
        "state": state,
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--production-repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--source-index", required=True)
    parser.add_argument("--source-image", required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--language", choices=tuple(LANGUAGE_SMOKE), required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cache-dir", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--signer-repo", default="nhestrompia/proofci")
    parser.add_argument("--production-signer-workflow", default="nhestrompia/proofci/.github/workflows/ci.yml")
    parser.add_argument("--experiment-signer-workflow", required=True)
    parser.add_argument("--experiment-source-ref", required=True)
    parser.add_argument("--experiment-source-digest", required=True)
    parser.add_argument("--warm-workers", type=int, default=2)
    parser.add_argument("--trusted-root", type=Path)
    parser.add_argument("--skip-smoke", action="store_true")
    args = parser.parse_args(argv)
    if args.warm_workers < 0:
        parser.error("--warm-workers must be zero or greater")
    try:
        report = measure_ready(args)
    except Exception as error:
        print(f"prototype_ready: {error}", file=sys.stderr)
        return 1
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"ready_seconds": report["ready_seconds"], "mode": report["mode"],
                      "squashfs_mib": report["squashfs_mib"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
