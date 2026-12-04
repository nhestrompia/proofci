"""CPU admission budgeting for heavyweight verifier tools."""

import os
import tempfile
import subprocess
import sys
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import resources, sandbox  # noqa: E402


class EffectiveCpuTests(unittest.TestCase):
    def test_explicit_budget_wins(self):
        with mock.patch.dict(os.environ, {"PROOFCI_CPU_BUDGET": "3"}):
            self.assertEqual(resources.effective_cpus(), 3)

    def test_invalid_explicit_budget_is_ignored(self):
        with mock.patch.dict(os.environ, {"PROOFCI_CPU_BUDGET": "soon"}), \
                mock.patch.object(resources.os, "sched_getaffinity", return_value={0, 1}, create=True):
            self.assertEqual(resources.effective_cpus(), 2)

    def test_cgroup_v2_quota_floors_to_whole_cpus(self):
        with tempfile.TemporaryDirectory() as tmp:
            cpu_max = Path(tmp) / "cpu.max"
            cpu_max.write_text("250000 100000\n")
            self.assertEqual(resources._cgroup_v2_cpus(cpu_max), 2)
            cpu_max.write_text("max 100000\n")
            self.assertIsNone(resources._cgroup_v2_cpus(cpu_max))


class CpuBudgetTests(unittest.TestCase):
    def test_lanes_never_exceed_the_budget(self):
        budget = resources.CpuBudget(2)
        active = 0
        peak = 0
        lock = threading.Lock()

        def work():
            nonlocal active, peak
            with budget.lane():
                with lock:
                    active += 1
                    peak = max(peak, active)
                time.sleep(0.01)
                with lock:
                    active -= 1

        threads = [threading.Thread(target=work) for _ in range(8)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        self.assertEqual(peak, 2)

    def test_nested_lane_is_reentrant_and_acquires_once(self):
        budget = resources.CpuBudget(1)
        acquisitions = 0
        original = budget._acquire

        def counted():
            nonlocal acquisitions
            acquisitions += 1
            return original()

        with mock.patch.object(budget, "_acquire", side_effect=counted):
            with budget.lane():
                with budget.lane():
                    pass
        self.assertEqual(acquisitions, 1)

    def test_lane_releases_on_error(self):
        budget = resources.CpuBudget(1)
        releases = 0
        original = budget._release

        def counted(descriptor):
            nonlocal releases
            releases += 1
            original(descriptor)

        with mock.patch.object(budget, "_release", side_effect=counted):
            with self.assertRaises(RuntimeError):
                with budget.lane():
                    raise RuntimeError("boom")
        self.assertEqual(releases, 1)

    def test_separate_budget_objects_share_file_lanes(self):
        with tempfile.TemporaryDirectory() as tmp:
            first = resources.CpuBudget(1, directory=tmp)
            second = resources.CpuBudget(1, directory=tmp)
            active = 0
            peak = 0
            lock = threading.Lock()

            def work(budget):
                nonlocal active, peak
                with budget.lane():
                    with lock:
                        active += 1
                        peak = max(peak, active)
                    time.sleep(0.01)
                    with lock:
                        active -= 1

            threads = [threading.Thread(target=work, args=(budget,))
                       for budget in (first, second) for _ in range(3)]
            for thread in threads:
                thread.start()
            for thread in threads:
                thread.join()
            self.assertEqual(peak, 1)

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_a_separate_process_waits_for_a_file_lane(self):
        with tempfile.TemporaryDirectory() as tmp:
            child = (
                "import sys\n"
                "from proofci.resources import CpuBudget\n"
                "with CpuBudget(1, directory=sys.argv[1]).lane():\n"
                "    print('acquired', flush=True)\n"
            )
            env = dict(os.environ)
            root = str(Path(__file__).resolve().parents[1])
            env["PYTHONPATH"] = root + os.pathsep + env.get("PYTHONPATH", "")
            budget = resources.CpuBudget(1, directory=tmp)
            with budget.lane():
                process = subprocess.Popen([sys.executable, "-c", child, tmp],
                                           stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                           text=True, env=env)
                time.sleep(0.15)
                self.assertIsNone(process.poll())
            out, err = process.communicate(timeout=5)
            self.assertEqual(process.returncode, 0, err)
            self.assertIn("acquired", out)


class SandboxClassificationTests(unittest.TestCase):

    def test_sandbox_admits_one_heavy_process_per_lane(self):
        active = 0
        peak = 0
        lock = threading.Lock()

        class FakeProcess:
            def __init__(self, *args, **kwargs):
                nonlocal active, peak
                with lock:
                    active += 1
                    peak = max(peak, active)
                self.pid = 12345
                self.returncode = 0

            def communicate(self, timeout=None):
                nonlocal active
                time.sleep(0.01)
                with lock:
                    active -= 1
                return b"", b""

        errors = []

        def run():
            try:
                sandbox.run(["lean", "A.lean"], writable=[], cwd=".", timeout=5)
            except Exception as error:
                errors.append(error)

        with mock.patch.dict(os.environ, {"PROOFCI_CPU_BUDGET": "1"}), \
                mock.patch.object(sandbox, "bwrap", return_value="/bin/true"), \
                mock.patch.object(sandbox.subprocess, "Popen", side_effect=FakeProcess):
            resources.reset_default_budget_for_tests()
            try:
                threads = [threading.Thread(target=run) for _ in range(3)]
                for thread in threads:
                    thread.start()
                for thread in threads:
                    thread.join()
            finally:
                resources.reset_default_budget_for_tests()
        self.assertEqual(errors, [])
        self.assertEqual(peak, 1)

    def test_heavy_tool_names_are_budgeted(self):
        for argv in (["lean", "A.lean"], ["/opt/bin/lake", "build"], ["leanexport"], ["nanoda_bin"],
                     ["charon", "cargo"], ["aeneas"], ["node", "differential.mjs"]):
            self.assertTrue(sandbox._cpu_heavy(argv), argv)
        for argv in (["sh", "-c", "lean"], [], ["cargo", "vendor"]):
            self.assertFalse(sandbox._cpu_heavy(argv), argv)


if __name__ == "__main__":
    unittest.main()
