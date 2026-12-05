"""CPU admission budgeting for heavyweight verifier tools."""

import os
import tempfile
import subprocess
import sys
import threading
import time
import unittest
from contextlib import contextmanager
from pathlib import Path
from unittest import mock

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import extract, resources, sandbox, typescript  # noqa: E402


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

        def counted(*args, **kwargs):
            nonlocal acquisitions
            acquisitions += 1
            return original(*args, **kwargs)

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

    def test_a_priority_lane_is_not_starved_by_regular_work(self):
        with tempfile.TemporaryDirectory() as tmp:
            budget = resources.CpuBudget(2, directory=tmp)
            entered = []
            entered_lock = threading.Lock()
            release = threading.Event()
            errors = []

            def regular(index):
                try:
                    with budget.lane(timeout=1):
                        with entered_lock:
                            entered.append(index)
                        release.wait(1)
                except Exception as error:
                    errors.append(error)

            threads = [threading.Thread(target=regular, args=(index,)) for index in range(2)]
            for thread in threads:
                thread.start()
            deadline = time.monotonic() + 1
            while len(entered) < 2 and time.monotonic() < deadline:
                time.sleep(0.005)
            self.assertEqual(len(entered), 2)
            try:
                started = time.monotonic()
                with budget.lane(timeout=0.5, priority=True):
                    pass
                self.assertLess(time.monotonic() - started, 0.5)
            finally:
                release.set()
                for thread in threads:
                    thread.join(1)
            self.assertFalse(errors)
            self.assertFalse(any(thread.is_alive() for thread in threads))

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_a_priority_lane_is_shared_across_processes(self):
        with tempfile.TemporaryDirectory() as tmp:
            child = (
                "import sys\n"
                "from proofci.resources import CpuBudget\n"
                "with CpuBudget(2, directory=sys.argv[1]).lane(priority=True):\n"
                "    print('acquired', flush=True)\n"
            )
            env = dict(os.environ)
            root = str(Path(__file__).resolve().parents[1])
            env["PYTHONPATH"] = root + os.pathsep + env.get("PYTHONPATH", "")
            budget = resources.CpuBudget(2, directory=tmp)
            entered = []
            entered_lock = threading.Lock()
            release_regular = threading.Event()

            def regular(index):
                with budget.lane(timeout=2):
                    with entered_lock:
                        entered.append(index)
                    release_regular.wait(2)

            holders = [threading.Thread(target=regular, args=(index,)) for index in range(2)]
            for thread in holders:
                thread.start()
            deadline = time.monotonic() + 1
            while len(entered) < 2 and time.monotonic() < deadline:
                time.sleep(0.005)
            self.assertEqual(len(entered), 2)
            try:
                with budget.lane(priority=True):
                    process = subprocess.Popen([sys.executable, "-c", child, tmp],
                                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                               text=True, env=env)
                    time.sleep(0.15)
                    self.assertIsNone(process.poll())
                out, err = process.communicate(timeout=5)
            finally:
                release_regular.set()
                for thread in holders:
                    thread.join(1)
            self.assertEqual(process.returncode, 0, err)
            self.assertIn("acquired", out)

    def test_priority_lanes_can_use_idle_regular_capacity(self):
        with tempfile.TemporaryDirectory() as tmp:
            budget = resources.CpuBudget(2, directory=tmp)
            active = 0
            peak = 0
            lock = threading.Lock()

            def work():
                nonlocal active, peak
                with budget.lane(timeout=1, priority=True):
                    with lock:
                        active += 1
                        peak = max(peak, active)
                    time.sleep(0.02)
                    with lock:
                        active -= 1

            threads = [threading.Thread(target=work) for _ in range(2)]
            for thread in threads:
                thread.start()
            for thread in threads:
                thread.join(1)
            self.assertFalse(any(thread.is_alive() for thread in threads))
            self.assertEqual(peak, 2)

    def test_mixed_priority_and_regular_lanes_stay_bounded(self):
        with tempfile.TemporaryDirectory() as tmp:
            budget = resources.CpuBudget(2, directory=tmp)
            active = 0
            regular_active = 0
            peak = 0
            regular_peak = 0
            lock = threading.Lock()
            errors = []

            def work(priority):
                nonlocal active, regular_active, peak, regular_peak
                try:
                    with budget.lane(timeout=1, priority=priority):
                        with lock:
                            active += 1
                            peak = max(peak, active)
                            if not priority:
                                regular_active += 1
                                regular_peak = max(regular_peak, regular_active)
                        time.sleep(0.01)
                        with lock:
                            active -= 1
                            if not priority:
                                regular_active -= 1
                except Exception as error:
                    errors.append(error)

            threads = [threading.Thread(target=work, args=(index >= 4,)) for index in range(6)]
            for thread in threads:
                thread.start()
            for thread in threads:
                thread.join(1)
            self.assertFalse(any(thread.is_alive() for thread in threads))
            self.assertFalse(errors)
            self.assertLessEqual(peak, 3)
            self.assertLessEqual(regular_peak, 2)

    def test_priority_fallback_admission_is_not_taken_by_regular_work(self):
        budget = resources.CpuBudget(1)
        budget._file_error = True
        entered = threading.Event()
        release = threading.Event()

        def regular():
            with budget.lane(timeout=1):
                entered.set()
                release.wait(1)

        thread = threading.Thread(target=regular)
        thread.start()
        self.assertTrue(entered.wait(1))
        try:
            with budget.lane(timeout=0.5, priority=True):
                pass
        finally:
            release.set()
            thread.join(1)
        self.assertFalse(thread.is_alive())

    def test_file_lane_admission_is_bounded_under_contention(self):
        if resources.fcntl is None:
            self.skipTest("file lane locks need fcntl")
        budget = resources.CpuBudget(1)
        started = time.monotonic()
        with mock.patch.object(resources.fcntl, "flock", side_effect=BlockingIOError):
            with self.assertRaises(resources.CpuAdmissionTimeout) as caught:
                with budget.lane(timeout=0.05):
                    pass
            with self.assertRaises(resources.CpuAdmissionTimeout):
                with budget.lane(timeout=0.05):
                    self.fail("a later command bypassed the contended file lock")
        self.assertFalse(caught.exception.deadline_exceeded)
        self.assertLess(time.monotonic() - started, 0.5)
        self.assertIn("command was not started", str(caught.exception))

    def test_an_expired_wall_deadline_is_not_admitted(self):
        budget = resources.CpuBudget(1)
        with self.assertRaises(resources.CpuAdmissionTimeout) as caught:
            with budget.lane(timeout=5, deadline=time.monotonic() - 0.01):
                pass
        self.assertTrue(caught.exception.deadline_exceeded)
        self.assertIn("wall deadline", str(caught.exception))

    def test_semaphore_fallback_admission_is_bounded(self):
        budget = resources.CpuBudget(1)
        budget._file_error = True
        self.assertTrue(budget._semaphore.acquire(blocking=False))
        try:
            started = time.monotonic()
            with self.assertRaises(resources.CpuAdmissionTimeout):
                with budget.lane(timeout=0.05):
                    pass
            self.assertLess(time.monotonic() - started, 0.5)
        finally:
            budget._semaphore.release()

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_fallback_holder_counts_against_later_file_admission(self):
        with tempfile.TemporaryDirectory() as tmp:
            fallback = resources.CpuBudget(1, directory=tmp)
            file_budget = resources.CpuBudget(1, directory=tmp)
            fallback._file_error = True
            with fallback.lane():
                with self.assertRaises(resources.CpuAdmissionTimeout):
                    with file_budget.lane(timeout=0.05):
                        self.fail("regular work exceeded the one-lane budget")
                with file_budget.lane(timeout=1, priority=True):
                    self.assertEqual(file_budget._process.active_priority, 1)
            with file_budget.lane(timeout=1):
                self.assertEqual(file_budget._process.active_regular, 1)

    def test_mixed_file_and_fallback_lanes_keep_the_process_limit(self):
        with tempfile.TemporaryDirectory() as tmp:
            first = resources.CpuBudget(1, directory=tmp)
            second = resources.CpuBudget(1, directory=tmp)
            calls = 0
            active = 0
            peak = 0
            entered = threading.Event()
            release_first = threading.Event()
            lock = threading.Lock()
            original = resources.fcntl.flock if resources.fcntl is not None else None

            def flaky_flock(descriptor, operation):
                nonlocal calls
                calls += 1
                if calls == 1:
                    return original(descriptor, operation)
                if operation & resources.fcntl.LOCK_UN:
                    return original(descriptor, operation)
                raise OSError("file locking failed")

            def work(budget, first_worker=False):
                nonlocal active, peak
                with budget.lane(timeout=2):
                    with lock:
                        active += 1
                        peak = max(peak, active)
                    if first_worker:
                        entered.set()
                        self.assertTrue(release_first.wait(1))
                    with lock:
                        active -= 1

            if resources.fcntl is None:
                self.skipTest("file lane locks need fcntl")
            with mock.patch.object(resources.fcntl, "flock", side_effect=flaky_flock):
                one = threading.Thread(target=work, args=(first, True))
                two = threading.Thread(target=work, args=(second,))
                one.start()
                self.assertTrue(entered.wait(1))
                two.start()
                time.sleep(0.05)
                release_first.set()
                one.join(2)
                two.join(2)
            self.assertFalse(one.is_alive())
            self.assertFalse(two.is_alive())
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

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_a_regular_waiter_is_not_overtaken_by_a_later_thread(self):
        with tempfile.TemporaryDirectory() as tmp:
            budget = resources.CpuBudget(1, directory=tmp)
            holder_entered = threading.Event()
            release_holder = threading.Event()
            order = []
            errors = []

            def holder():
                with budget.lane(timeout=2):
                    holder_entered.set()
                    release_holder.wait(2)

            def waiter(name):
                try:
                    with budget.lane(timeout=2):
                        order.append(name)
                        time.sleep(0.02)
                except Exception as error:
                    errors.append(error)

            holding = threading.Thread(target=holder)
            holding.start()
            self.assertTrue(holder_entered.wait(1))
            first = threading.Thread(target=waiter, args=("first",))
            first.start()
            deadline = time.monotonic() + 1
            while not list(Path(tmp).glob("ticket-*")) and time.monotonic() < deadline:
                time.sleep(0.005)
            self.assertTrue(list(Path(tmp).glob("ticket-*")), "the first waiter did not queue")
            second = threading.Thread(target=waiter, args=("second",))
            second.start()
            release_holder.set()
            holding.join(2)
            first.join(2)
            second.join(2)
            self.assertFalse(errors)
            self.assertFalse(any(thread.is_alive() for thread in (holding, first, second)))
            self.assertEqual(order[:2], ["first", "second"])

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_a_crashed_waiters_ticket_does_not_block_admission(self):
        with tempfile.TemporaryDirectory() as tmp:
            child = (
                "import os, sys\n"
                "from proofci.resources import CpuBudget\n"
                "CpuBudget(1, directory=sys.argv[1])._create_admission_ticket(False)\n"
                "os._exit(0)\n"
            )
            env = dict(os.environ)
            root = str(Path(__file__).resolve().parents[1])
            env["PYTHONPATH"] = root + os.pathsep + env.get("PYTHONPATH", "")
            process = subprocess.run([sys.executable, "-c", child, tmp], env=env,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=5)
            self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
            self.assertTrue(list(Path(tmp).glob("ticket-*")))
            with resources.CpuBudget(1, directory=tmp).lane(timeout=1):
                pass
            self.assertFalse(list(Path(tmp).glob("ticket-*")))

    @unittest.skipUnless(resources.fcntl is not None, "file lane locks need fcntl")
    def test_regular_file_lanes_are_fifo_across_processes(self):
        with tempfile.TemporaryDirectory() as tmp:
            child = (
                "import sys, time\n"
                "from proofci.resources import CpuBudget\n"
                "with CpuBudget(1, directory=sys.argv[1]).lane(timeout=3):\n"
                "    with open(sys.argv[2], 'a') as out:\n"
                "        out.write(sys.argv[3] + '\\n')\n"
                "    time.sleep(0.03)\n"
            )
            env = dict(os.environ)
            root = str(Path(__file__).resolve().parents[1])
            env["PYTHONPATH"] = root + os.pathsep + env.get("PYTHONPATH", "")
            order_path = Path(tmp) / "order.txt"
            budget = resources.CpuBudget(1, directory=tmp)
            holder_entered = threading.Event()
            release_holder = threading.Event()

            def holder():
                with budget.lane(timeout=3):
                    holder_entered.set()
                    release_holder.wait(3)

            holding = threading.Thread(target=holder)
            holding.start()
            self.assertTrue(holder_entered.wait(1))

            def spawn(name):
                return subprocess.Popen([sys.executable, "-c", child, tmp, str(order_path), name],
                                        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                        text=True, env=env)

            def queued(count):
                deadline = time.monotonic() + 1
                while time.monotonic() < deadline:
                    if len(list(Path(tmp).glob("ticket-*"))) >= count:
                        return True
                    time.sleep(0.005)
                return False

            waiter = spawn("waiter")
            self.assertTrue(queued(1), "the cross-process waiter did not queue")
            competitor = spawn("competitor")
            self.assertTrue(queued(2), "the cross-process competitor did not queue")
            release_holder.set()
            waiter_out, waiter_err = waiter.communicate(timeout=5)
            competitor_out, competitor_err = competitor.communicate(timeout=5)
            holding.join(2)
            self.assertFalse(holding.is_alive())
            self.assertEqual(waiter.returncode, 0, waiter_out + waiter_err)
            self.assertEqual(competitor.returncode, 0, competitor_out + competitor_err)
            self.assertEqual(order_path.read_text().splitlines(), ["waiter", "competitor"])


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

    def test_sandbox_reports_queued_timeout_without_starting_the_process(self):
        with tempfile.TemporaryDirectory() as tmp:
            holder = resources.CpuBudget(1, directory=tmp)
            held = holder.lane()
            held.__enter__()
            try:
                waiting = resources.CpuBudget(1, directory=tmp)
                with mock.patch.object(resources, "default_budget", return_value=waiting),                         mock.patch.object(sandbox, "bwrap", return_value="/bin/true"),                         mock.patch.object(sandbox.subprocess, "Popen") as popen:
                    started = time.monotonic()
                    result = sandbox.run(["lean", "A.lean"], writable=[], cwd=".", timeout=0.05)
                self.assertLess(time.monotonic() - started, 0.5)
                popen.assert_not_called()
                self.assertEqual(result.status, 124)
                self.assertTrue(result.timed_out)
                self.assertTrue(result.queued)
                self.assertFalse(result.deadline_exceeded)
                self.assertIn("command was not started", result.output)
            finally:
                held.__exit__(None, None, None)

    def test_sandbox_never_starts_a_heavy_process_with_an_expired_deadline(self):
        with mock.patch.object(sandbox.subprocess, "Popen") as popen:
            result = sandbox.run(["lean", "A.lean"], writable=[], cwd=".", timeout=5,
                                 deadline=time.monotonic() - 0.01)
        popen.assert_not_called()
        self.assertEqual(result.status, 124)
        self.assertTrue(result.timed_out)
        self.assertTrue(result.queued)
        self.assertTrue(result.deadline_exceeded)
        self.assertIn("wall deadline", result.output)

    def test_execution_timeout_still_starts_after_admission(self):
        seen = []

        class FakeProcess:
            pid = 12345
            returncode = 0

            def __init__(self, *args, **kwargs):
                pass

            def communicate(self, timeout=None):
                seen.append(timeout)
                return b"", b""

        @contextmanager
        def delayed_lane(timeout=None, deadline=None):
            time.sleep(0.05)
            yield

        with mock.patch.object(resources, "cpu_lane", side_effect=lambda **kwargs: delayed_lane(**kwargs)),                 mock.patch.object(sandbox, "bwrap", return_value="/bin/true"),                 mock.patch.object(sandbox.subprocess, "Popen", side_effect=FakeProcess):
            result = sandbox.run(["lean", "A.lean"], writable=[], cwd=".", timeout=5,
                                 deadline=time.monotonic() + 10)
        self.assertEqual(result.status, 0)
        self.assertEqual(seen, [5])

    def test_a_wall_deadline_caps_execution_after_admission(self):
        seen = []

        class FakeProcess:
            pid = 12345
            returncode = 0

            def __init__(self, *args, **kwargs):
                pass

            def communicate(self, timeout=None):
                seen.append(timeout)
                return b"", b""

        @contextmanager
        def delayed_lane(timeout=None, deadline=None):
            time.sleep(0.05)
            yield

        with mock.patch.object(resources, "cpu_lane", side_effect=lambda **kwargs: delayed_lane(**kwargs)), \
                mock.patch.object(sandbox, "bwrap", return_value="/bin/true"), \
                mock.patch.object(sandbox.subprocess, "Popen", side_effect=FakeProcess):
            result = sandbox.run(["lean", "A.lean"], writable=[], cwd=".", timeout=5,
                                 deadline=time.monotonic() + 1)
        self.assertEqual(result.status, 0)
        self.assertEqual(len(seen), 1)
        self.assertGreater(seen[0], 0)
        self.assertLess(seen[0], 5)

    def test_a_queued_translator_reports_infrastructure_instead_of_unsupported_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "checkout"
            root.mkdir()
            (root / "src.ts").write_text("export function f(x: number): number { return x; }\n")
            result = sandbox.Result(124, "no CPU lane became available; the command was not started",
                                    True, queued=True)
            with mock.patch.object(sandbox, "run", return_value=result):
                with self.assertRaises(extract.InfrastructureFailure) as caught:
                    (Path(tmp) / "work").mkdir()
                    typescript.extract(root, ".", Path(tmp) / "work", ["src.ts::f"])
            self.assertIn("did not start", str(caught.exception))
            self.assertIn("command was not started", str(caught.exception))

    def test_heavy_tool_names_are_budgeted(self):
        for argv in (["lean", "A.lean"], ["/opt/bin/lake", "build"], ["leanexport"], ["nanoda_bin"],
                     ["charon", "cargo"], ["aeneas"], ["node", "differential.mjs"]):
            self.assertTrue(sandbox._cpu_heavy(argv), argv)
        for argv in (["sh", "-c", "lean"], [], ["cargo", "vendor"]):
            self.assertFalse(sandbox._cpu_heavy(argv), argv)


if __name__ == "__main__":
    unittest.main()
