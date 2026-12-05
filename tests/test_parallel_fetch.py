import shutil
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import check, typescript  # noqa: E402


class ParallelTypeScriptFetchTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="proofci-fetch-test-"))
        self.addCleanup(lambda: shutil.rmtree(self.tmp, ignore_errors=True))
        self.base = self.tmp / "base"
        self.head = self.tmp / "head"
        self.vendor = self.tmp / "vendor"
        for path in (self.base, self.head, self.vendor):
            path.mkdir()
        self.manifest = mock.Mock(language="typescript", crate=".")

    def run_fetch(self, install):
        with mock.patch.object(check, "_manifest_or_none", return_value=self.manifest), \
             mock.patch.object(typescript, "install", side_effect=install):
            check.fetch(self.base, self.head, self.vendor)

    def test_head_and_base_installs_overlap(self):
        calls = []
        lock = threading.Lock()

        def install(checkout, package, vendor, work):
            with lock:
                calls.append((checkout, package, vendor, work))
            time.sleep(0.35)

        started = time.monotonic()
        self.run_fetch(install)
        elapsed = time.monotonic() - started

        self.assertEqual(len(calls), 2)
        self.assertLess(elapsed, 0.65, f"installs did not overlap: {elapsed:.3f}s")
        self.assertEqual({call[2] for call in calls}, {self.vendor, self.vendor / "base"})

    def test_base_failure_is_still_recorded_without_blocking_the_head(self):
        def install(checkout, package, vendor, work):
            if checkout == self.base:
                raise RuntimeError("stale base lockfile")

        self.run_fetch(install)
        self.assertTrue((self.vendor / "base" / typescript.INDEX).is_file())

    def test_head_failure_still_fails_fetch(self):
        def install(checkout, package, vendor, work):
            if checkout == self.head:
                raise RuntimeError("head lockfile broken")

        with self.assertRaisesRegex(RuntimeError, "head lockfile broken"):
            self.run_fetch(install)


if __name__ == "__main__":
    unittest.main()
