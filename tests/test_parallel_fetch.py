import shutil
import sys
import tempfile
import threading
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
        both_started = threading.Barrier(2, timeout=10)

        def install(checkout, package, vendor, work):
            # Neither installation can finish until the other has entered.
            both_started.wait()
            calls.append((checkout, vendor, work))

        self.run_fetch(install)
        self.assertEqual(len(calls), 2)
        paths = {checkout: (vendor, work) for checkout, vendor, work in calls}
        head_vendor, head_work = paths[self.head]
        base_vendor, base_work = paths[self.base]
        self.assertEqual(head_vendor, self.vendor)
        self.assertEqual(base_vendor, self.vendor / "base")
        self.assertNotEqual(head_work, base_work)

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
