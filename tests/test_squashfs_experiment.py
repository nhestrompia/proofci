"""Focused unit tests for the disposable squashfs cold-delivery harness."""

import contextlib
import hashlib
import http.server
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

import yaml

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "experimental" / "squashfs"
sys.path.insert(0, str(SCRIPTS))


def load(name):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


pull_oci = load("pull_oci")
prototype_ready = load("prototype_ready")
compare_manifest_tree = load("compare_manifest_tree")
shard_runner = load("shard_runner")
experiment_common = load("experiment_common")
fast_runner_import = load("fast_runner_import")
skeleton_runner = load("skeleton_runner")


def add_file(tar, name, data, mode=0o644):
    info = tarfile.TarInfo(name)
    info.size = len(data)
    info.mode = mode
    info.mtime = 1234567890
    tar.addfile(info, io.BytesIO(data))


class RunnerExportTests(unittest.TestCase):
    def make_export(self):
        stream = io.BytesIO()
        private = b"complete private proof bytes"
        normal = b"normal payload bytes"
        with tarfile.open(fileobj=stream, mode="w|") as tar:
            etc = tarfile.TarInfo("etc")
            etc.type = tarfile.DIRTYPE
            etc.mode = 0o755
            tar.addfile(etc)
            add_file(tar, "etc/passwd", b"root:x:0:0::/root:/bin/sh\n")
            opt = tarfile.TarInfo("opt")
            opt.type = tarfile.DIRTYPE
            opt.mode = 0o755
            tar.addfile(opt)
            add_file(tar, "opt/tool", normal, 0o755)
            add_file(tar, "opt/lib/file.olean.private", private)
            link = tarfile.TarInfo("opt/tool-link")
            link.type = tarfile.SYMTYPE
            link.linkname = "/opt/tool"
            tar.addfile(link)
            hard = tarfile.TarInfo("opt/tool-hard")
            hard.type = tarfile.LNKTYPE
            hard.linkname = "opt/tool"
            tar.addfile(hard)
        return stream.getvalue(), normal, private

    def test_streams_runner_without_opt_and_manifest_hashes_every_payload_byte(self):
        data, normal, private = self.make_export()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            command = [
                sys.executable, str(SCRIPTS / "runner_export.py"),
                "--runner-tar", str(root / "runner.tar"),
                "--manifest", str(root / "manifest.json"),
                "--stats", str(root / "stats.json"),
            ]
            completed = subprocess.run(command, input=data, capture_output=True)
            self.assertEqual(completed.returncode, 0, completed.stderr.decode())
            with tarfile.open(root / "runner.tar") as runner:
                names = set(runner.getnames())
            self.assertIn("etc/passwd", names)
            self.assertIn("opt", names)
            self.assertNotIn("opt/tool", names)
            manifest = json.loads((root / "manifest.json").read_text())
            entries = manifest["entries"]
            self.assertEqual(entries["tool"]["sha256"], hashlib.sha256(normal).hexdigest())
            self.assertEqual(entries["lib/file.olean.private"]["sha256"], hashlib.sha256(private).hexdigest())
            self.assertEqual(entries["lib/file.olean.private"]["size"], len(private))
            self.assertEqual(entries["tool-link"]["type"], "symlink")
            self.assertEqual(entries["tool-link"]["target"], "/opt/tool")
            self.assertEqual(entries["tool-hard"]["type"], "file")
            self.assertEqual(entries["tool-hard"]["sha256"], hashlib.sha256(normal).hexdigest())
            stats = json.loads((root / "stats.json").read_text())
            self.assertEqual(stats["olean_private_bytes"], len(private))
            self.assertEqual(stats["bytes"], len(private) + 2 * len(normal))

    def test_rejects_device_nodes_inside_payload(self):
        stream = io.BytesIO()
        with tarfile.open(fileobj=stream, mode="w|") as tar:
            opt = tarfile.TarInfo("opt")
            opt.type = tarfile.DIRTYPE
            tar.addfile(opt)
            device = tarfile.TarInfo("opt/device")
            device.type = tarfile.CHRTYPE
            device.devmajor = 1
            device.devminor = 3
            tar.addfile(device)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            completed = subprocess.run([
                sys.executable, str(SCRIPTS / "runner_export.py"),
                "--runner-tar", str(root / "runner.tar"),
                "--manifest", str(root / "manifest.json"),
                "--stats", str(root / "stats.json"),
            ], input=stream.getvalue(), capture_output=True)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn(b"unsupported device", completed.stderr)


class TransferTests(unittest.TestCase):
    def test_parallel_ranges_assemble_and_validate_exact_digest(self):
        data = bytes((index * 37 + 11) % 256 for index in range(1024 * 1024 + 17))

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                match = re.fullmatch(r"bytes=(\d+)-(\d+)", self.headers.get("Range", ""))
                if not match:
                    self.send_error(400)
                    return
                start, end = int(match.group(1)), int(match.group(2))
                block = data[start:end + 1]
                self.send_response(206)
                self.send_header("Content-Range", f"bytes {start}-{end}/{len(data)}")
                self.send_header("Content-Length", str(len(block)))
                self.end_headers()
                self.wfile.write(block)

            def log_message(self, format, *args):
                pass

        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with tempfile.TemporaryDirectory() as temp:
                destination = Path(temp) / "blob"
                url = f"http://127.0.0.1:{server.server_port}/blob"
                digest = "sha256:" + hashlib.sha256(data).hexdigest()
                actual, written, download_seconds, hash_seconds, part_count = pull_oci.stream_blob_parallel(
                    url, "unused", digest, destination, len(data), 3)
                self.assertEqual(actual, hashlib.sha256(data).hexdigest())
                self.assertEqual(written, len(data))
                self.assertEqual(destination.read_bytes(), data)
                self.assertEqual(part_count, 3)
                self.assertGreaterEqual(download_seconds, 0)
                self.assertGreaterEqual(hash_seconds, 0)
        finally:
            server.shutdown()
            server.server_close()

    def test_parallel_range_resumes_a_short_response_without_rewriting_bytes(self):
        class Response:
            def __init__(self, blocks):
                self.blocks = list(blocks)

            def read(self, count):
                if not self.blocks:
                    return b""
                block = self.blocks.pop(0)
                return block[:count]

        class Connection:
            def close(self):
                pass

        responses = [
            (Connection(), Response([b"partial", b""])),
            (Connection(), Response([b"X" * 14])),
        ]

        def open_range(_url, _token, start, _end):
            self.assertLessEqual(len(responses), 2)
            if len(responses) == 2:
                self.assertEqual(start, 0)
            else:
                self.assertEqual(start, 7)
            return responses.pop(0)

        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "blob"
            fd = os.open(path, os.O_WRONLY | os.O_CREAT)
            try:
                with mock.patch.object(pull_oci, "open_range", side_effect=open_range) as opened:
                    written = pull_oci.download_range("http://unused", "token", 0, 20, fd)
                    self.assertEqual(written, 21)
                    self.assertEqual(opened.call_count, 2)
            finally:
                os.close(fd)
            self.assertEqual(path.read_bytes(), b"partial" + b"X" * 14)

    def test_range_part_count_is_configurable_and_bounded(self):
        with mock.patch.dict(os.environ, {"PROOFCI_OCI_RANGE_PARTS": "24"}):
            self.assertEqual(pull_oci.range_part_count(), 24)
        with mock.patch.dict(os.environ, {"PROOFCI_OCI_RANGE_PARTS": "99"}):
            self.assertEqual(pull_oci.range_part_count(), 32)
        with mock.patch.dict(os.environ, {"PROOFCI_OCI_RANGE_PARTS": "invalid"}):
            self.assertEqual(pull_oci.range_part_count(), 12)

    def test_range_slices_cover_every_byte_once(self):
        slices = pull_oci.range_slices(10, 3)
        self.assertEqual(slices, [(0, 3), (4, 7), (8, 9)])
        covered = [byte for start, end in slices for byte in range(start, end + 1)]
        self.assertEqual(covered, list(range(10)))

    def test_cache_hit_avoids_network_and_corrupt_cache_refreshes(self):
        data = b"cache-validated bytes" * 100
        requests = []

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                requests.append(self.path)
                self.send_response(200)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, format, *args):
                pass

        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                outdir, cache = root / "out", root / "cache"
                outdir.mkdir()
                url = f"http://127.0.0.1:{server.server_port}/blob"
                digest = "sha256:" + hashlib.sha256(data).hexdigest()
                first = pull_oci.fetch_blob(url, "unused", digest, "proofci-opt.squashfs", outdir, len(data), cache)
                self.assertEqual(first[2]["cache"], "miss")
                self.assertEqual(len(requests), 1)
                second = pull_oci.fetch_blob(url, "unused", digest, "proofci-opt.squashfs", outdir, len(data), cache)
                self.assertEqual(second[2]["cache"], "hit")
                self.assertEqual(len(requests), 1)
                cached = pull_oci.cache_path(cache, digest, "proofci-opt.squashfs")
                cached.write_bytes(b"corrupt" + data[7:])
                third = pull_oci.fetch_blob(url, "unused", digest, "proofci-opt.squashfs", outdir, len(data), cache)
                self.assertEqual(third[2]["cache"], "refresh")
                self.assertEqual(len(requests), 2)
                self.assertEqual(cached.read_bytes(), data)
        finally:
            server.shutdown()
            server.server_close()

    def test_corrupt_or_partial_transfer_is_not_published_to_cache(self):
        data = b"exact payload bytes"
        payloads = [b"corrupt payload bytes", data[:-3]]
        current = payloads[0]

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                self.send_response(200)
                self.send_header("Content-Length", str(len(current)))
                self.end_headers()
                self.wfile.write(current)

            def log_message(self, format, *args):
                pass

        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                outdir, cache = root / "out", root / "cache"
                outdir.mkdir()
                url = f"http://127.0.0.1:{server.server_port}/blob"
                digest = "sha256:" + hashlib.sha256(data).hexdigest()
                for payload in payloads:
                    current = payload
                    with self.assertRaises(RuntimeError):
                        pull_oci.fetch_blob(url, "unused", digest, "proofci-opt.squashfs", outdir, len(data), cache)
                    cached = pull_oci.cache_path(cache, digest, "proofci-opt.squashfs")
                    self.assertFalse(cached.exists())
                    self.assertEqual(list(cache.glob("*.tmp-*")), [])
        finally:
            server.shutdown()
            server.server_close()


class IdentityValidationTests(unittest.TestCase):
    def root(self):
        return {
            "schema": "proofci-squashfs-root-v2",
            "arch": "amd64",
            "language": "rust",
            "source_commit": "c" * 40,
            "source_index": "sha256:" + "1" * 64,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "2" * 64,
            "squashfs_sha256": "3" * 64,
            "squashfs_compressor": "zstd",
            "squashfs_block_size": 131072,
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
            "runner_compressed_bytes": 12345,
        }

    def validate(self, path, root, expected=None):
        expected = expected or root
        path.write_text(json.dumps(root))
        return prototype_ready.validate_root(path, "amd64", "rust", "c" * 40,
                                             expected["source_index"], expected["source_image"])

    def test_reference_and_layer_title_validation_are_strict(self):
        repo, digest = pull_oci.parse_reference("ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64)
        self.assertEqual(repo, "nhestrompia/proofci-toolchain")
        self.assertEqual(digest, "sha256:" + "a" * 64)
        with self.assertRaises(ValueError):
            pull_oci.parse_reference("ghcr.io/nhestrompia/proofci-toolchain:latest")
        with self.assertRaises(ValueError):
            pull_oci.safe_title("../root.json")

    def test_attested_root_binds_language_arch_source_and_runner_identity(self):
        root = self.root()
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "root.json"
            self.assertEqual(self.validate(path, root), root)
            for key, value in (
                ("language", "typescript"),
                ("source_index", "sha256:" + "9" * 64),
                ("source_image", root["source_image"][:-1] + "0"),
                ("runner_image", "ghcr.io/nhestrompia/proofci-toolchain:latest"),
            ):
                changed = dict(root, **{key: value})
                with self.assertRaises(ValueError, msg=key):
                    self.validate(path, changed, root)
            changed = dict(root, arch="arm64")
            path.write_text(json.dumps(changed))
            with self.assertRaises(ValueError):
                prototype_ready.validate_root(path, "amd64", "rust", "c" * 40, root["source_index"], root["source_image"])

    def test_make_root_records_the_signed_language_binding(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            payload = root / "proofci-opt.squashfs"
            payload.write_bytes(b"squashfs")
            runner_payload = root / "proofci-runner.squashfs"
            runner_payload.write_bytes(b"runner")
            stats = root / "stats.json"
            stats.write_text(json.dumps({"files": 1, "bytes": 8, "symlinks": 0, "hardlinks": 0}))
            completed = subprocess.run([
                sys.executable, str(SCRIPTS / "make_root.py"),
                "--out", str(root / "root.json"), "--arch", "arm64", "--language", "typescript",
                "--source-commit", "c" * 40, "--source-index", "sha256:" + "1" * 64,
                "--source-image", "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "2" * 64,
                "--squashfs", str(payload), "--runner-image", "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
                "--runner-compressed-bytes", "123", "--runner-squashfs", str(runner_payload),
                "--split-stats", str(stats),
                "--block-size", "131072", "--compression-level", "19", "--compressor", "zstd",
            ], capture_output=True)
            self.assertEqual(completed.returncode, 0, completed.stderr.decode())
            data = json.loads((root / "root.json").read_text())
            self.assertEqual(data["schema"], "proofci-squashfs-root-v2")
            self.assertEqual((data["arch"], data["language"]), ("arm64", "typescript"))
            self.assertEqual(data["squashfs_sha256"], hashlib.sha256(b"squashfs").hexdigest())
            self.assertEqual(data["runner_squashfs_sha256"], hashlib.sha256(b"runner").hexdigest())


class AttestationRetryTests(unittest.TestCase):
    def test_retry_uses_the_same_strict_verification_policy(self):
        failure = subprocess.CalledProcessError(1, ["gh"], stderr="not indexed yet")
        calls = []

        def fake_run(command, **kwargs):
            calls.append(command)
            if len(calls) == 1:
                raise failure
            return subprocess.CompletedProcess(command, 0, "", "")

        with mock.patch.object(experiment_common.subprocess, "run", side_effect=fake_run),              mock.patch.object(experiment_common.time, "sleep", return_value=None):
            experiment_common.verify_attestation("root.json", "nhestrompia/proofci",
                                                 "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
                                                 "refs/heads/t3/cold-language-squashfs", "b" * 40)
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[0], calls[1])
        self.assertIn("--signer-workflow", calls[0])
        self.assertIn("--source-digest", calls[0])


class MountCommandTests(unittest.TestCase):
    def test_squashfs_mount_is_read_only_isolated_and_parallel(self):
        with tempfile.TemporaryDirectory() as temp:
            payload = Path(temp) / "payload.squashfs"
            mount = Path(temp) / "mount"
            commands = []

            def run(command, **kwargs):
                commands.append(command)
                return subprocess.CompletedProcess(command, 0, "", "")

            with mock.patch.object(prototype_ready.subprocess, "run", side_effect=run):
                prototype_ready.mount_squashfs(payload, mount)
            self.assertEqual(len(commands), 1)
            command = commands[0]
            self.assertIn("ro,nosuid,nodev,threads=4", command)
            self.assertEqual(command[-2:], [str(payload), str(mount)])

    def test_squashfs_mount_retries_without_parallel_threads(self):
        with tempfile.TemporaryDirectory() as temp:
            payload = Path(temp) / "payload.squashfs"
            mount = Path(temp) / "mount"
            commands = []

            def run(command, **kwargs):
                commands.append(command)
                return subprocess.CompletedProcess(command, 0 if len(commands) == 2 else 1, "", "bad option")

            with mock.patch.object(prototype_ready.subprocess, "run", side_effect=run):
                prototype_ready.mount_squashfs(payload, mount)
            self.assertEqual(len(commands), 2)
            self.assertIn("threads=4", commands[0][5])
            self.assertEqual(commands[1][5], "ro,nosuid,nodev")


class RunnerMountTests(unittest.TestCase):
    def test_skeleton_contains_only_mount_structure(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "skeleton.tar"
            skeleton_runner.write_skeleton(path)
            with tarfile.open(path) as tar:
                members = {member.name: member for member in tar}
            self.assertIn("usr", members)
            self.assertIn("etc", members)
            self.assertEqual(members["bin"].linkname, "usr/bin")
            self.assertEqual(members["lib64"].linkname, "usr/lib64")
            self.assertTrue(all(not member.isfile() for member in members.values()))

    def test_runner_binds_runtime_directories_but_not_managed_filesystems(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in ("usr", "etc", "var", "opt", "proc", "dev", "tmp", "run"):
                (root / name).mkdir()
            (root / ".dockerenv").write_text("")
            if hasattr(os, "symlink"):
                os.symlink("usr/bin", root / "bin")
            options = prototype_ready.runner_bind_options(root)
            mounts = [options[index + 1] for index, value in enumerate(options) if value == "-v"]
            self.assertIn(f"{root / 'usr'}:/usr:ro", mounts)
            self.assertIn(f"{root / 'etc'}:/etc:ro", mounts)
            self.assertIn(f"{root / 'var'}:/var:ro", mounts)
            self.assertIn(f"{root / 'run'}:/run:ro", mounts)
            self.assertNotIn(f"{root / 'opt'}:/opt:ro", mounts)
            self.assertNotIn(f"{root / 'proc'}:/proc:ro", mounts)
            self.assertNotIn(f"{root / 'bin'}:/bin:ro", mounts)
            self.assertEqual(len(mounts), 4)


class RunnerShardTests(unittest.TestCase):
    def make_runner_tar(self, path):
        with tarfile.open(path, "w") as tar:
            directory = tarfile.TarInfo("usr/bin")
            directory.type = tarfile.DIRTYPE
            directory.mode = 0o755
            tar.addfile(directory)
            add_file(tar, "usr/bin/tool", b"t" * 1000, 0o755)
            add_file(tar, "usr/bin/other", b"o" * 900, 0o755)
            link = tarfile.TarInfo("usr/bin/tool-hard")
            link.type = tarfile.LNKTYPE
            link.linkname = "usr/bin/tool"
            tar.addfile(link)
            symlink = tarfile.TarInfo("usr/bin/tool-link")
            symlink.type = tarfile.SYMTYPE
            symlink.linkname = "/usr/bin/tool"
            tar.addfile(symlink)

    def test_shards_preserve_the_runner_union_and_keep_hardlinks_with_targets(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "runner.tar"
            self.make_runner_tar(source)
            paths, loads = shard_runner.split_runner_tar(source, root / "shards", 2)
            self.assertEqual(len(paths), 2)
            self.assertEqual(sum(loads), 1900)
            contents = {}
            hardlinks = []
            for index, shard in enumerate(paths):
                with tarfile.open(shard) as tar:
                    names = set(tar.getnames())
                    self.assertIn("usr/bin", names)
                    for member in tar:
                        if member.isfile():
                            contents[member.name] = tar.extractfile(member).read()
                        elif member.islnk():
                            hardlinks.append((index, member.name, member.linkname, member.linkname in names))
            self.assertEqual(contents["usr/bin/tool"], b"t" * 1000)
            self.assertEqual(contents["usr/bin/other"], b"o" * 900)
            self.assertEqual(len(hardlinks), 1)
            self.assertEqual(hardlinks[0][1], "usr/bin/tool-hard")
            self.assertTrue(hardlinks[0][3])

    def test_shard_compression_is_deterministic_zstd(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "layer.tar"
            path.write_bytes(bytes(range(256)) * 1024)
            first = shard_runner.zstd_compress(path)
            initial = first.read_bytes()
            first.unlink()
            second = shard_runner.zstd_compress(path)
            self.assertEqual(initial, second.read_bytes())
            self.assertEqual(initial[:4], b"\x28\xb5\x2f\xfd")


class MountSafetyTests(unittest.TestCase):
    def test_only_kernel_absence_of_squashfs_is_a_safe_fallback(self):
        self.assertTrue(prototype_ready.unsupported_squashfs(
            prototype_ready.MountError("mount: /mnt: unknown filesystem type 'squashfs'")))
        for text in (
            "wrong fs type, bad option, bad superblock, missing codepage or helper program",
            "mount: /mnt: permission denied",
            "unknown filesystem type 'erofs'",
        ):
            self.assertFalse(prototype_ready.unsupported_squashfs(prototype_ready.MountError(text)), text)

    def test_language_smoke_closure_is_exact(self):
        self.assertIn("/opt/cargo/bin/cargo", prototype_ready.LANGUAGE_SMOKE["rust"])
        self.assertIn("test ! -e /opt/node", prototype_ready.LANGUAGE_SMOKE["rust"])
        self.assertIn("/opt/node/bin/node", prototype_ready.LANGUAGE_SMOKE["typescript"])
        self.assertIn("test ! -e /opt/rustup", prototype_ready.LANGUAGE_SMOKE["typescript"])
        self.assertIn("touch /opt/.proofci-write-test", prototype_ready.READONLY_SMOKE)


class TmpfsTransportTests(unittest.TestCase):
    def capacity(self, free, memory):
        with contextlib.ExitStack() as stack:
            stack.enter_context(mock.patch.object(prototype_ready.sys, "platform", "linux"))
            stack.enter_context(mock.patch.object(prototype_ready.os.path, "isdir", return_value=True))
            stack.enter_context(mock.patch.object(prototype_ready.shutil, "disk_usage", return_value=mock.Mock(free=free)))
            stack.enter_context(mock.patch.object(prototype_ready, "memory_available_bytes", return_value=memory))
            return prototype_ready.tmpfs_capacity_available(2 * 1024**3)

    def test_tmpfs_capacity_requires_free_space_and_memory_headroom(self):
        self.assertTrue(self.capacity(5 * 1024**3, 6 * 1024**3))
        self.assertFalse(self.capacity(2 * 1024**3, 6 * 1024**3))
        self.assertFalse(self.capacity(5 * 1024**3, 4 * 1024**3))
        with mock.patch.object(prototype_ready.sys, "platform", "darwin"):
            self.assertFalse(prototype_ready.tmpfs_capacity_available(1))


class PrototypePipelineTests(unittest.TestCase):
    def test_inert_runner_pull_starts_early_but_use_waits_for_verification(self):
        index_digest = "sha256:" + "1" * 64
        arch_digest = "sha256:" + "2" * 64
        squashfs = b"squashfs payload"
        squashfs_digest = hashlib.sha256(squashfs).hexdigest()
        events = []

        root = {
            "schema": "proofci-squashfs-root-v2",
            "arch": "amd64",
            "language": "rust",
            "source_commit": "c" * 40,
            "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "squashfs_sha256": squashfs_digest,
            "squashfs_compressor": "zstd",
            "squashfs_block_size": 131072,
            "squashfs_bytes": len(squashfs),
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
            "runner_compressed_bytes": 12345,
            "payload_uncompressed_bytes": len(squashfs),
            "payload_files": 1,
        }

        def fake_pull_artifact(reference, outdir, username, password, layer_callback=None, cache_dir=None, large_layer_dir=None):
            outdir.mkdir(parents=True, exist_ok=True)
            root_path = outdir / "root.json"
            payload_dir = outdir
            if large_layer_dir:
                selected = large_layer_dir(len(squashfs))
                if selected is not None:
                    payload_dir = Path(selected)
                    events.append("tmpfs-selected")
            payload_path = payload_dir / "proofci-opt.squashfs"
            root_path.write_text(json.dumps(root))
            events.append("root-downloaded")
            if layer_callback:
                layer_callback("root.json", root_path)
            payload_path.write_bytes(squashfs)
            events.append("payload-downloaded")
            return ({"root.json": str(root_path), "proofci-opt.squashfs": str(payload_path)},
                    {"layers": [
                        {"title": "root.json", "digest": "sha256:" + hashlib.sha256(root_path.read_bytes()).hexdigest(), "bytes": root_path.stat().st_size, "cache": "miss"},
                        {"title": "proofci-opt.squashfs", "digest": "sha256:" + squashfs_digest, "bytes": len(squashfs), "cache": "miss"},
                    ]})

        def fake_verify(reference, *args):
            events.append("verify-production" if reference.startswith("oci://") else "verify-artifact")

        def fake_run(command, **kwargs):
            if command[:2] == ["docker", "run"]:
                events.append("smoke")
            elif command[:2] == ["sudo", "mount"]:
                events.append("mount")
            return subprocess.CompletedProcess(command, 0, "", "")

        class FakeRunnerPull:
            def __init__(self, image):
                events.append("runner-pull-start")

            def wait(self, timeout=None):
                events.append("runner-pull-wait")
                return 0

            def poll(self):
                return None

            def terminate(self):
                events.append("runner-pull-terminate")

            def kill(self):
                events.append("runner-pull-kill")

        def fake_start_runner_pull(image):
            return FakeRunnerPull(image)

        args = type("Args", (), {
            "artifact": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64,
            "production_repository": "ghcr.io/nhestrompia/proofci-toolchain",
            "source_commit": "c" * 40,
            "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "arch": "amd64",
            "language": "rust",
            "cache_dir": None,
            "signer_repo": "nhestrompia/proofci",
            "production_signer_workflow": "nhestrompia/proofci/.github/workflows/ci.yml",
            "experiment_signer_workflow": "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
            "experiment_source_ref": "refs/heads/t3/cold-language-squashfs",
            "experiment_source_digest": "b" * 40,
            "warm_workers": 0,
        })()
        with tempfile.TemporaryDirectory() as temp:
            args.work = Path(temp) / "work"
            tmpfs = Path(temp) / "shm" / "proofci-squashfs-test"
            tmpfs.mkdir(parents=True)
            with mock.patch.object(prototype_ready, "verify_attestation", side_effect=fake_verify), \
                 mock.patch.object(prototype_ready, "pull_artifact", side_effect=fake_pull_artifact), \
                 mock.patch.object(prototype_ready, "mount_options", return_value={"ro", "nosuid", "nodev"}), \
                 mock.patch.object(prototype_ready, "start_kernel_preheat", return_value=None), \
                 mock.patch.object(prototype_ready, "start_runner_pull", side_effect=fake_start_runner_pull), \
                 mock.patch.object(prototype_ready, "tmpfs_capacity_available", return_value=True), \
                 mock.patch.object(prototype_ready.tempfile, "mkdtemp", return_value=str(tmpfs)), \
                 mock.patch.object(prototype_ready.subprocess, "run", side_effect=fake_run):
                report = prototype_ready.measure_ready(args)
        self.assertEqual(report["mode"], "squashfs")
        self.assertIn("tmpfs-selected", events)
        self.assertEqual(report["state"]["transport_dir"], str(tmpfs))
        self.assertLess(events.index("runner-pull-start"), events.index("verify-artifact"))
        self.assertLess(events.index("verify-artifact"), events.index("mount"))
        self.assertLess(events.index("verify-production"), events.index("mount"))
        self.assertLess(events.index("mount"), events.index("runner-pull-wait"))
        self.assertLess(events.index("runner-pull-wait"), events.index("smoke"))
        self.assertIn("fetch_verify_prepare_seconds", report["timings"])
        self.assertEqual(report["mount_options"], ["nodev", "nosuid", "ro"])
        self.assertIsNone(report["state"]["warm_hot_files"])

    def test_failed_root_attestation_terminates_the_speculative_inert_pull(self):
        index_digest = "sha256:" + "1" * 64
        arch_digest = "sha256:" + "2" * 64
        squashfs = b"squashfs payload"
        events = []
        root = {
            "schema": "proofci-squashfs-root-v2", "arch": "amd64", "language": "rust",
            "source_commit": "c" * 40, "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "squashfs_sha256": hashlib.sha256(squashfs).hexdigest(), "squashfs_compressor": "zstd",
            "squashfs_block_size": 131072, "squashfs_bytes": len(squashfs),
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
            "runner_compressed_bytes": 12345, "payload_uncompressed_bytes": len(squashfs), "payload_files": 1,
        }

        def fake_pull_artifact(reference, outdir, username, password, layer_callback=None, cache_dir=None, large_layer_dir=None):
            outdir.mkdir(parents=True, exist_ok=True)
            root_path = outdir / "root.json"
            root_path.write_text(json.dumps(root))
            if layer_callback:
                layer_callback("root.json", root_path)
            return {"root.json": str(root_path)}, {"layers": []}

        def fake_verify(reference, *args):
            if reference.startswith("oci://"):
                return
            raise RuntimeError("bad artifact provenance")

        class FakeRunnerPull:
            def poll(self):
                return None

            def terminate(self):
                events.append("terminated")

            def wait(self, timeout=None):
                events.append("wait")
                return 0

            def kill(self):
                events.append("killed")

        args = type("Args", (), {
            "artifact": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64,
            "production_repository": "ghcr.io/nhestrompia/proofci-toolchain",
            "source_commit": "c" * 40, "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "arch": "amd64", "language": "rust", "cache_dir": None,
            "signer_repo": "nhestrompia/proofci",
            "production_signer_workflow": "nhestrompia/proofci/.github/workflows/ci.yml",
            "experiment_signer_workflow": "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
            "experiment_source_ref": "refs/heads/t3/cold-language-squashfs",
            "experiment_source_digest": "b" * 40,
            "warm_workers": 0, "skip_smoke": True,
        })()
        with tempfile.TemporaryDirectory() as temp:
            args.work = Path(temp) / "work"
            with mock.patch.object(prototype_ready, "verify_attestation", side_effect=fake_verify), \
                 mock.patch.object(prototype_ready, "pull_artifact", side_effect=fake_pull_artifact), \
                 mock.patch.object(prototype_ready, "start_kernel_preheat", return_value=None), \
                 mock.patch.object(prototype_ready, "start_runner_pull", return_value=FakeRunnerPull()):
                with self.assertRaises(RuntimeError, msg="bad artifact provenance"):
                    prototype_ready.measure_ready(args)
        self.assertEqual(events, ["terminated", "wait"])

    def test_negative_warm_worker_count_is_rejected_before_any_fetch(self):
        with self.assertRaises(SystemExit):
            prototype_ready.main([
                "--artifact", "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64,
                "--production-repository", "ghcr.io/nhestrompia/proofci-toolchain",
                "--source-commit", "c" * 40,
                "--source-index", "sha256:" + "1" * 64,
                "--source-image", "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "2" * 64,
                "--arch", "amd64", "--language", "rust",
                "--work", "work", "--out", "out.json",
                "--experiment-signer-workflow", "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
                "--experiment-source-ref", "refs/heads/t3/cold-language-squashfs",
                "--experiment-source-digest", "b" * 40,
                "--warm-workers", "-1",
            ])

    def test_only_kernel_absence_falls_back_to_the_signed_source_image(self):
        index_digest = "sha256:" + "1" * 64
        arch_digest = "sha256:" + "2" * 64
        squashfs = b"squashfs payload"
        events = []
        root = {
            "schema": "proofci-squashfs-root-v2", "arch": "amd64", "language": "rust",
            "source_commit": "c" * 40, "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "squashfs_sha256": hashlib.sha256(squashfs).hexdigest(), "squashfs_compressor": "zstd",
            "squashfs_block_size": 131072, "squashfs_bytes": len(squashfs),
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
            "runner_compressed_bytes": 12345, "payload_uncompressed_bytes": len(squashfs), "payload_files": 1,
        }

        def fake_pull_artifact(reference, outdir, username, password, layer_callback=None, cache_dir=None, large_layer_dir=None):
            outdir.mkdir(parents=True, exist_ok=True)
            root_path = outdir / "root.json"
            payload_path = outdir / "proofci-opt.squashfs"
            root_path.write_text(json.dumps(root))
            payload_path.write_bytes(squashfs)
            if layer_callback:
                layer_callback("root.json", root_path)
            return ({"root.json": str(root_path), "proofci-opt.squashfs": str(payload_path)},
                    {"layers": [{"title": "proofci-opt.squashfs", "digest": "sha256:" + hashlib.sha256(squashfs).hexdigest(), "bytes": len(squashfs)}]})

        def fake_run(command, **kwargs):
            if command[:2] == ["sudo", "mount"]:
                events.append("mount")
                return subprocess.CompletedProcess(command, 1, "", "mount: unknown filesystem type 'squashfs'")
            if command[:2] == ["docker", "pull"]:
                events.append("pull-source" if arch_digest in command[-1] else "pull-runner")
            elif command[:2] == ["docker", "run"]:
                events.append("smoke")
            return subprocess.CompletedProcess(command, 0, "", "")

        args = type("Args", (), {
            "artifact": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64,
            "production_repository": "ghcr.io/nhestrompia/proofci-toolchain",
            "source_commit": "c" * 40, "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "arch": "amd64", "language": "rust", "cache_dir": None,
            "signer_repo": "nhestrompia/proofci",
            "production_signer_workflow": "nhestrompia/proofci/.github/workflows/ci.yml",
            "experiment_signer_workflow": "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
            "experiment_source_ref": "refs/heads/t3/cold-language-squashfs",
            "experiment_source_digest": "b" * 40,
            "warm_workers": 0,
            "skip_smoke": False,
        })()
        with tempfile.TemporaryDirectory() as temp:
            args.work = Path(temp) / "work"
            with mock.patch.object(prototype_ready, "verify_attestation", return_value=None), \
                 mock.patch.object(prototype_ready, "pull_artifact", side_effect=fake_pull_artifact), \
                 mock.patch.object(prototype_ready, "start_kernel_preheat", return_value=None), \
                 mock.patch.object(prototype_ready, "start_runner_pull", return_value=mock.Mock(wait=mock.Mock(return_value=0))), \
                 mock.patch.object(prototype_ready.subprocess, "run", side_effect=fake_run):
                report = prototype_ready.measure_ready(args)
        self.assertEqual(report["mode"], "fallback-signed-docker-pull")
        self.assertIsNone(report["state"]["opt_mount"])
        self.assertEqual(report["state"]["image"], root["source_image"])
        self.assertLess(events.index("mount"), events.index("pull-source"))
        self.assertIn("fallback_signed_image_pull_seconds", report["timings"])
        self.assertEqual(report["mount_options"], [])


class FastRunnerImportTests(unittest.TestCase):
    def test_layout_names_the_exact_canonical_digest_and_a_local_tag(self):
        manifest_digest = "sha256:" + "a" * 64
        config_digest = "sha256:" + "b" * 64
        layer_digest = "sha256:" + "c" * 64
        raw_manifest = json.dumps({
            "mediaType": fast_runner_import.OCI_MANIFEST,
            "config": {"digest": config_digest},
            "layers": [{"digest": layer_digest}],
        }).encode()
        manifest = json.loads(raw_manifest)
        layout = fast_runner_import.build_layout(
            "nhestrompia/proofci-toolchain",
            "ghcr.io/nhestrompia/proofci-toolchain@" + manifest_digest,
            manifest_digest, raw_manifest, manifest,
            {"os": "linux", "architecture": "amd64"})
        index = json.loads(layout["index"])
        descriptor = index["manifests"][0]
        canonical = "ghcr.io/nhestrompia/proofci-toolchain@" + manifest_digest
        self.assertEqual(descriptor["digest"], manifest_digest)
        self.assertEqual(descriptor["annotations"]["io.containerd.image.name"], canonical)
        self.assertEqual(descriptor["annotations"]["org.opencontainers.image.ref.name"], manifest_digest)
        self.assertEqual(descriptor["platform"], {"os": "linux", "architecture": "amd64"})
        legacy = json.loads(layout["legacy_manifest"])
        self.assertEqual(legacy[0]["Layers"], ["blobs/sha256/" + "c" * 64])
        self.assertTrue(legacy[0]["RepoTags"][0].endswith(":proofci-fast-" + "a" * 32))

    def test_fast_runner_helper_is_opt_in_and_carries_the_exact_digest_reference(self):
        image = "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "d" * 64
        with mock.patch.dict(os.environ, {"PROOFCI_FAST_RUNNER_IMPORT": "1", "PROOFCI_FAST_RUNNER_REPORT": "report.json"}), \
             mock.patch.object(prototype_ready.subprocess, "Popen", return_value=mock.Mock()) as popen, \
             mock.patch.object(prototype_ready.tempfile, "mkdtemp", return_value="/tmp/proofci-fast-test"):
            prototype_ready.start_runner_pull(image)
        command = popen.call_args.args[0]
        self.assertIn("fast_runner_import.py", command[1])
        self.assertIn("--reference", command)
        self.assertIn(image, command)
        self.assertIn("/tmp/proofci-fast-test", command)
        self.assertIn("report.json", command)

    def test_fast_runner_helper_is_not_the_default_pull_path(self):
        image = "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "d" * 64
        with mock.patch.dict(os.environ, {}, clear=True), \
             mock.patch.object(prototype_ready.subprocess, "Popen", return_value=mock.Mock()) as popen:
            prototype_ready.start_runner_pull(image)
        self.assertEqual(popen.call_args.args[0], ["docker", "pull", "-q", image])

    def test_verify_attestation_can_use_an_explicit_trusted_root(self):
        with mock.patch.object(experiment_common, "run", return_value=subprocess.CompletedProcess([], 0)) as run:
            experiment_common.verify_attestation(
                "oci://example.test/image@sha256:" + "1" * 64,
                "owner/repo", "owner/repo/.github/workflows/ci.yml",
                "refs/heads/main", "a" * 40, "trusted_root.jsonl")
        command = run.call_args.args[0]
        self.assertIn("--custom-trusted-root", command)
        self.assertIn("trusted_root.jsonl", command)

    def test_verify_attestation_omits_a_custom_root_by_default(self):
        with mock.patch.object(experiment_common, "run", return_value=subprocess.CompletedProcess([], 0)) as run:
            experiment_common.verify_attestation(
                "oci://example.test/image@sha256:" + "1" * 64,
                "owner/repo", "owner/repo/.github/workflows/ci.yml",
                "refs/heads/main", "a" * 40)
        self.assertNotIn("--custom-trusted-root", run.call_args.args[0])


class ManifestComparisonTests(unittest.TestCase):
    def test_compare_detects_changed_payload_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "tree"
            root.mkdir()
            (root / "tool").write_bytes(b"correct")
            entries, totals = compare_manifest_tree.scan(root)
            manifest_path = Path(temp) / "manifest.json"
            manifest_path.write_text(json.dumps({"schema": "proofci-payload-manifest-v1", "entries": entries, "totals": totals}))
            result = compare_manifest_tree.compare(manifest_path, root)
            self.assertTrue(result["same"])
            (root / "tool").write_bytes(b"changed")
            result = compare_manifest_tree.compare(manifest_path, root)
            self.assertFalse(result["same"])
            self.assertEqual(result["differences"], ["tool"])


class HotWarmTests(unittest.TestCase):
    def test_priority_puts_shared_runtime_before_language_specific_artifacts(self):
        warm_mount = load("warm_mount")
        self.assertLess(warm_mount.priority(Path("proofci/x.olean")), warm_mount.priority(Path("lean/x.olean")))
        self.assertLess(warm_mount.priority(Path("lean/x.olean")), warm_mount.priority(Path("aeneas/x.olean")))
        self.assertTrue(warm_mount.hot_file(Path("x.olean")))
        self.assertTrue(warm_mount.hot_file(Path("x.olean.private")))
        self.assertTrue(warm_mount.hot_file(Path("x.olean.server")))
        self.assertTrue(warm_mount.hot_file(Path("x.ir")))
        self.assertTrue(warm_mount.hot_file(Path("x.ir.sig")))
        self.assertTrue(warm_mount.hot_file(Path("x.snap")))
        self.assertTrue(warm_mount.hot_file(Path("x.rmeta")))
        self.assertTrue(warm_mount.hot_file(Path("x.rlib")))
        self.assertFalse(warm_mount.hot_file(Path("x.ilean")))
        self.assertFalse(warm_mount.hot_file(Path("libleanshared.so")))

    def test_collect_streams_only_hot_proof_artifacts_in_shared_first_order(self):
        warm_mount = load("warm_mount")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            files = {
                "aeneas/late.olean": 0o644,
                "lean/middle.olean": 0o644,
                "lean/lib/lean/libleanshared.so": 0o644,
                "proofci/first.olean": 0o644,
                "proofci/lean-runtime-cache/build/headers/typescript.snap": 0o644,
                "proofci/proofci/check.py": 0o644,
                "rustup/toolchains/nightly/bin/rustc": 0o755,
                "rustup/toolchains/nightly/lib/libstd.rlib": 0o644,
                "rustup/toolchains/nightly/lib/libcore.rmeta": 0o644,
                "node/bin/node": 0o755,
            }
            for name, mode in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"x")
                path.chmod(mode)
            self.assertEqual([path.relative_to(root).as_posix() for path in warm_mount.collect(root)], [
                "proofci/first.olean",
                "proofci/lean-runtime-cache/build/headers/typescript.snap",
                "lean/middle.olean",
                "aeneas/late.olean",
                "rustup/toolchains/nightly/lib/libcore.rmeta",
                "rustup/toolchains/nightly/lib/libstd.rlib",
            ])

    def test_hot_warm_reads_every_matching_byte_and_reports_completion(self):
        warm_mount = load("warm_mount")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "mount"
            root.mkdir()
            (root / "a.olean").write_bytes(b"a" * 10)
            (root / "b.olean.private").write_bytes(b"b" * 11)
            (root / "c.ilean").write_bytes(b"ignored")
            (root / "d.ir").write_bytes(b"d" * 5)
            if hasattr(os, "symlink"):
                os.symlink("/etc/passwd", root / "escape.olean")
            report = Path(temp) / "warm.json"
            self.assertEqual(warm_mount.warm(root, report, 1), 0)
            data = json.loads(report.read_text())
            self.assertEqual(data["status"], "complete")
            self.assertEqual(data["candidate_files"], 3)
            self.assertEqual(data["read_bytes"], 26)


class ConsumerAnalysisTests(unittest.TestCase):
    def test_sample_rows_are_aggregated_into_pairwise_savings(self):
        analyze_consumer = load("analyze_consumer")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for treatment, action_seconds, verifier in (("production", 80, 20), ("prototype", 40, 30)):
                directory = root / f"language-squashfs-consumer-{treatment}-ledger-amd64-s1-r1"
                directory.mkdir()
                (directory / "context.env").write_text(
                    f"arch=amd64\ncase=ledger\ntreatment={treatment}\nsample=1\n")
                (directory / "action-timing.env").write_text(
                    f"action_started_epoch_ms=1000\naction_ended_epoch_ms={1000 + action_seconds * 1000}\n")
                if treatment == "prototype":
                    (directory / "prepare-timing.env").write_text(
                        "prepare_started_epoch_ms=0\nprepare_ended_epoch_ms=5000\n")
                    (directory / "repeat-action-timing.env").write_text(
                        "repeat_started_epoch_ms=1000\nrepeat_ended_epoch_ms=21000\n")
                    (directory / "repeat-host-timing.json").write_text(json.dumps({"fetch_check_seconds": 18.5}))
                    (directory / "repeat-report.json").write_text(json.dumps({
                        "replay_context": {"image_provenance": "verified"}}))
                    (directory / "repeat-step-outcome").write_text("success\n")
                    (directory / "repeat-passed").write_text("true\n")
                (directory / "report.json").write_text(json.dumps({
                    "timings_seconds": {"total": verifier},
                    "replay_context": {"image_provenance": "verified"},
                }))
                (directory / "step-outcome").write_text("success\n")
                (directory / "passed").write_text("true\n")
            rows = analyze_consumer.read_rows(root)
            self.assertEqual(len(rows), 2)
            summary = analyze_consumer.aggregate(rows)
            comparison = summary["comparisons"][0]
            self.assertEqual(comparison["production_end_to_end_seconds"], 80)
            self.assertEqual(comparison["treatment_end_to_end_seconds"], 45)
            self.assertEqual(comparison["saving_percent"], 43.8)
            prototype = next(row for row in rows if row["treatment"] == "prototype")
            self.assertEqual(prototype["repeat_action_seconds"], 20)
            self.assertEqual(prototype["repeat_host_timing"]["fetch_check_seconds"], 18.5)
            self.assertEqual(prototype["repeat_image_provenance"], "verified")
            self.assertIn("Repeat warmed prototype", analyze_consumer.markdown(rows, summary))

    def test_log_parser_separates_image_resolution_from_fetch_and_check(self):
        analyze_consumer = load("analyze_consumer")
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "job.log"
            events = [
                ("2026-12-13T14:38:36.0000000Z", "Refuse runners that aren't GitHub-hosted"),
                ("2026-12-13T14:38:37.0000000Z", "Check out the protected base"),
                ("2026-12-13T14:38:38.0000000Z", "Check out the candidate"),
                ("2026-12-13T14:38:39.0000000Z", "Resolve, verify and pull the toolchain"),
                ("2026-12-13T14:39:09.0000000Z", "Verify guarantees"),
                ("2026-12-13T14:39:39.0000000Z", "Check approved policy"),
            ]
            path.write_text("".join(
                f"{when} ##[start-action display={name};id=x]\n" for when, name in events)
                + "2026-12-13T14:39:08.0000000Z Pulled toolchain in 29s\n")
            parsed = analyze_consumer.parse_log(path)
            self.assertEqual(parsed["image_step_seconds"], 30)
            self.assertEqual(parsed["verify_step_seconds"], 30)
            self.assertEqual(parsed["reported_image_pull_seconds"], 29)


class WorkflowShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "squashfs-artifact.yml").read_text())

    def test_build_matrix_is_language_specific_and_bounded(self):
        build = self.workflow["jobs"]["build"]
        self.assertEqual(build["strategy"]["matrix"]["arch"], ["amd64", "arm64"])
        self.assertEqual(build["strategy"]["matrix"]["language"], ["rust", "typescript"])
        self.assertLessEqual(build["strategy"]["max-parallel"], 2)
        text = "\n".join(step.get("run", "") for step in build["steps"])
        self.assertIn('tag="$SOURCE_COMMIT-$LANGUAGE"', text)
        self.assertIn('--language "${{ matrix.language }}"', text)
        self.assertIn("squashfs-runner-experiment-${{ github.sha }}-${{ matrix.language }}-${{ matrix.arch }}", text)
        self.assertIn("experimental/squashfs/shard_runner.py", text)
        self.assertIn("--shards 1", text)
        self.assertIn("squashfs-experiment-${{ github.sha }}-${{ matrix.language }}-${{ matrix.arch }}", text)
        self.assertIn('COMPRESSOR="${COMPRESSOR:-lz4}"', text)
        self.assertNotIn('COMPRESSOR="${COMPRESSOR:-zstd}"', text)
        self.assertEqual(self.workflow[True]["workflow_dispatch"]["inputs"]["compressor"]["default"], "lz4")

    def test_client_verification_covers_cache_isolation_and_cleanup(self):
        verify = self.workflow["jobs"]["verify-client"]
        self.assertEqual(verify["needs"], "build")
        self.assertEqual(verify["strategy"]["max-parallel"], 1)
        text = "\n".join(step.get("run", "") for step in verify["steps"])
        self.assertIn("--cache-dir", text)
        self.assertIn('("cold", cold, "miss"), ("warm", warm, "hit")', text)
        self.assertIn('{"ro", "nosuid", "nodev"}.issubset', text)
        self.assertIn("cleanup_mount.py", text)
        self.assertIn("a prototype squashfs mount survived cleanup", text)

    def test_old_measurement_debris_is_not_part_of_the_focused_workflow(self):
        self.assertNotIn("measure", self.workflow["jobs"])
        self.assertNotIn("validate-actions", self.workflow["jobs"])
        for name in ("baseline_ready.py", "measure_docker_pull.py", "paired_cycle.py", "validate_actions.py", "run_action_case.py"):
            self.assertFalse((SCRIPTS / name).exists(), name)

    def test_consumer_delivery_changes_do_not_rebuild_identical_artifacts(self):
        push = self.workflow[True]["push"] if True in self.workflow else self.workflow["on"]["push"]
        paths = set(push["paths"])
        self.assertIn("experimental/squashfs/runner_export.py", paths)
        self.assertIn("experimental/squashfs/push_oci.py", paths)
        self.assertNotIn("experimental/squashfs/prototype_ready.py", paths)
        self.assertNotIn("experimental/squashfs/pull_oci.py", paths)
        self.assertNotIn("experimental/squashfs/**", paths)


if __name__ == "__main__":
    unittest.main()
