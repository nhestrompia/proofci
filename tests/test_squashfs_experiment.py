"""Focused unit tests for the disposable squashfs cold-delivery harness."""

import hashlib
import http.server
import threading
import importlib.util
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest import mock
from pathlib import Path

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
measure_docker_pull = load("measure_docker_pull")
prototype_ready = load("prototype_ready")
compare_manifest_tree = load("compare_manifest_tree")
paired_cycle = load("paired_cycle")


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
            names = set()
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


class ParallelRangeDownloadTests(unittest.TestCase):
    def test_parallel_ranges_assemble_and_validate_exact_digest(self):
        data = bytes((index * 37 + 11) % 256 for index in range(1024 * 1024 + 17))

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                match = __import__("re").fullmatch(r"bytes=(\d+)-(\d+)", self.headers.get("Range", ""))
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

    def test_range_slices_cover_every_byte_once(self):
        slices = pull_oci.range_slices(10, 3)
        self.assertEqual(slices, [(0, 3), (4, 7), (8, 9)])
        covered = [byte for start, end in slices for byte in range(start, end + 1)]
        self.assertEqual(covered, list(range(10)))



class PullTrackerTests(unittest.TestCase):
    def test_records_transfer_verify_extract_and_tail_phases(self):
        tracker = measure_docker_pull.PullTracker(0.0)
        events = [
            (0.0, "Pulling fs layer"),
            (0.1, "Downloading"),
            (0.5, "Verifying checksum"),
            (0.6, "Download complete"),
            (0.7, "Extracting"),
            (1.5, "Pull complete"),
        ]
        for when, status in events:
            tracker.event({"id": "layer", "status": status}, when)
        report = tracker.finish(2.0)
        self.assertEqual(report["download_union_seconds"], 0.5)
        self.assertEqual(report["verify_union_seconds"], 0.1)
        self.assertEqual(report["extract_union_seconds"], 0.8)
        self.assertEqual(report["tail_after_last_download_seconds"], 1.5)
        self.assertEqual(report["tail_after_last_extract_seconds"], 0.5)
        self.assertEqual(report["layer_count"], 1)

    def test_parallel_layer_union_and_overlap_do_not_double_count(self):
        tracker = measure_docker_pull.PullTracker(0.0)
        for layer, start, end, extract_end in (("a", 0.0, 1.0, 2.0), ("b", 0.5, 1.5, 2.5)):
            tracker.event({"id": layer, "status": "Pulling fs layer"}, start)
            tracker.event({"id": layer, "status": "Download complete"}, end)
            tracker.event({"id": layer, "status": "Extracting"}, end)
            tracker.event({"id": layer, "status": "Pull complete"}, extract_end)
        report = tracker.finish(3.0)
        self.assertEqual(report["download_union_seconds"], 1.5)
        self.assertEqual(report["download_extract_overlap_seconds"], 0.5)
        self.assertEqual(report["extract_union_seconds"], 1.5)


class IdentityValidationTests(unittest.TestCase):
    def test_reference_and_layer_title_validation_are_strict(self):
        repo, digest = pull_oci.parse_reference("ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64)
        self.assertEqual(repo, "nhestrompia/proofci-toolchain")
        self.assertEqual(digest, "sha256:" + "a" * 64)
        with self.assertRaises(ValueError):
            pull_oci.parse_reference("ghcr.io/nhestrompia/proofci-toolchain:latest")
        with self.assertRaises(ValueError):
            pull_oci.safe_title("../root.json")

    def test_attested_root_must_match_exact_source_identity(self):
        root = {
            "schema": "proofci-squashfs-root-v1",
            "arch": "amd64",
            "source_commit": "c" * 40,
            "source_index": "sha256:" + "1" * 64,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "2" * 64,
            "squashfs_sha256": "3" * 64,
            "squashfs_compressor": "zstd",
            "squashfs_block_size": 131072,
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "4" * 64,
            "runner_compressed_bytes": 12345,
        }
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "root.json"
            path.write_text(json.dumps(root))
            validated = prototype_ready.validate_root(path, "amd64", "c" * 40, root["source_index"], root["source_image"])
            self.assertEqual(validated, root)
            with self.assertRaises(ValueError):
                prototype_ready.validate_root(path, "arm64", "c" * 40, root["source_index"], root["source_image"])
            invalid = dict(root, squashfs_block_size=130000)
            path.write_text(json.dumps(invalid))
            with self.assertRaises(ValueError):
                prototype_ready.validate_root(path, "amd64", "c" * 40, root["source_index"], root["source_image"])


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


class PairedComparisonTests(unittest.TestCase):
    def test_paired_statistics_include_signed_reduction_and_variance(self):
        baselines = [{"repetition": 1, "ready_seconds": 100.0}, {"repetition": 2, "ready_seconds": 80.0}]
        prototypes = [{"repetition": 1, "ready_seconds": 30.0}, {"repetition": 2, "ready_seconds": 40.0}]
        result = paired_cycle.compare(baselines, prototypes, "ready_seconds")
        self.assertEqual(result["pairs"][0]["reduction_percent"], 70.0)
        self.assertEqual(result["pairs"][1]["reduction_percent"], 50.0)
        self.assertEqual(result["mean_reduction_percent"], 60.0)
        self.assertEqual(result["mean_difference_seconds"], -55.0)
        self.assertGreater(result["stdev_reduction_percent"], 0)


class PrototypePipelineTests(unittest.TestCase):
    def test_runner_pull_waits_for_both_attestations_while_download_can_continue(self):
        index_digest = "sha256:" + "1" * 64
        arch_digest = "sha256:" + "2" * 64
        squashfs = b"squashfs payload"
        squashfs_digest = hashlib.sha256(squashfs).hexdigest()
        events = []

        root = {
            "schema": "proofci-squashfs-root-v1",
            "arch": "amd64",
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

        def fake_pull_artifact(reference, outdir, username, password, layer_callback=None):
            outdir.mkdir(parents=True, exist_ok=True)
            root_path = outdir / "root.json"
            payload_path = outdir / "proofci-opt.squashfs"
            root_path.write_text(json.dumps(root))
            events.append("root-downloaded")
            if layer_callback:
                layer_callback("root.json", root_path)
            payload_path.write_bytes(squashfs)
            events.append("payload-downloaded")
            return ({"root.json": str(root_path), "proofci-opt.squashfs": str(payload_path)},
                    {"layers": [
                        {"title": "root.json", "digest": "sha256:" + hashlib.sha256(root_path.read_bytes()).hexdigest(), "bytes": root_path.stat().st_size},
                        {"title": "proofci-opt.squashfs", "digest": "sha256:" + squashfs_digest, "bytes": len(squashfs)},
                    ]})

        def fake_verify(reference, *args):
            events.append("verify-production" if reference.startswith("oci://") else "verify-artifact")

        def fake_run(command, **kwargs):
            if command[:2] == ["docker", "pull"]:
                events.append("runner-pull")
            elif command[:2] == ["docker", "run"]:
                events.append("smoke")
            elif command[:2] == ["sudo", "mount"]:
                events.append("mount")
            return subprocess.CompletedProcess(command, 0, "", "")

        args = type("Args", (), {
            "artifact": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "a" * 64,
            "production_repository": "ghcr.io/nhestrompia/proofci-toolchain",
            "source_commit": "c" * 40,
            "source_index": index_digest,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@" + arch_digest,
            "arch": "amd64",
            "signer_repo": "nhestrompia/proofci",
            "production_signer_workflow": "nhestrompia/proofci/.github/workflows/ci.yml",
            "experiment_signer_workflow": "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
            "experiment_source_ref": "refs/heads/t3/cold-toolchain-delivery",
            "experiment_source_digest": "b" * 40,
        })()
        with tempfile.TemporaryDirectory() as temp:
            args.work = Path(temp) / "work"
            fake_popen = mock.Mock(return_value=mock.Mock(pid=4321))
            with mock.patch.object(prototype_ready, "verify_attestation", side_effect=fake_verify), \
                 mock.patch.object(prototype_ready, "pull_artifact", side_effect=fake_pull_artifact), \
                 mock.patch.object(prototype_ready.subprocess, "run", side_effect=fake_run), \
                 mock.patch.object(prototype_ready.subprocess, "Popen", fake_popen):
                report = prototype_ready.measure_ready(args)
        self.assertEqual(report["mode"], "squashfs")
        self.assertLess(events.index("verify-production"), events.index("runner-pull"))
        self.assertLess(events.index("verify-artifact"), events.index("runner-pull"))
        self.assertLess(events.index("runner-pull"), events.index("mount"))
        self.assertLess(events.index("mount"), events.index("smoke"))
        self.assertIn("fetch_verify_prepare_seconds", report["timings"])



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
        self.assertFalse(warm_mount.hot_file(Path("x.ilean")))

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


class WorkflowShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "squashfs-artifact.yml").read_text())

    def test_measurements_are_interleaved_on_both_architectures_and_uploaded_on_failure(self):
        measure = self.workflow["jobs"]["measure"]
        self.assertEqual(measure["needs"], "build")
        self.assertEqual(measure["strategy"]["matrix"]["arch"], ["amd64", "arm64"])
        self.assertEqual(measure["strategy"]["matrix"]["order"], ["baseline-first", "prototype-first"])
        command = next(step for step in measure["steps"] if "paired_cycle.py" in step.get("run", ""))["run"]
        self.assertIn('--order "${{ matrix.order }}"', command)
        self.assertIn("--repetitions 2", command)
        upload = measure["steps"][-1]
        self.assertEqual(upload["if"], "always()")
        self.assertIn("squashfs-paired-", upload["with"]["name"])

    def test_consumer_side_installs_no_hidden_dependencies(self):
        for job_name in ("measure", "validate-actions"):
            text = "\n".join(step.get("run", "") for step in self.workflow["jobs"][job_name]["steps"])
            self.assertNotIn("apt-get install", text)
            self.assertNotIn("mksquashfs", text)
            self.assertNotIn("tar2sqfs", text)

    def test_controls_cover_rust_and_typescript_positive_and_negative_cases(self):
        validate = "\n".join(step.get("run", "") for step in self.workflow["jobs"]["validate-actions"]["steps"])
        self.assertIn("validate_actions.py", validate)
        script = (SCRIPTS / "validate_actions.py").read_text()
        for label in ("prototype-rust-pass", "prototype-rust-pass-warm", "prototype-rust-fail", "prototype-ts-pass", "prototype-ts-fail",
                      "baseline-rust-pass", "baseline-ts-pass"):
            self.assertIn(label, script)
        self.assertIn("PROOFCI_OPT_HOST_MOUNT", (ROOT / "action" / "run.py").read_text())


    def test_compressor_is_an_explicit_bounded_workflow_input(self):
        inputs = self.workflow[True]["workflow_dispatch"]["inputs"] if True in self.workflow else self.workflow["on"]["workflow_dispatch"]["inputs"]
        self.assertEqual(inputs["compressor"]["default"], "zstd")
        self.assertEqual(inputs["block_size"]["default"], "131072")
        build = "\n".join(step.get("run", "") for step in self.workflow["jobs"]["build"]["steps"])
        self.assertIn('if [[ "$COMPRESSOR" != zstd && "$COMPRESSOR" != lz4 ]]', build)
        self.assertIn('--compressor "$COMPRESSOR"', build)
        self.assertIn('--compressor "${COMPRESSOR:-zstd}"', build)


if __name__ == "__main__":
    unittest.main()
