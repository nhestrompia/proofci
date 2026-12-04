"""Effective CPU detection and admission for heavyweight verifier tools."""

import os
import threading
import time
from contextlib import contextmanager
from pathlib import Path

try:
    import fcntl
except ImportError:  # pragma: no cover - verifier production systems are Unix
    fcntl = None

DEFAULT_ADMISSION_TIMEOUT = 600


def _positive_integer(text):
    try:
        value = int(str(text).strip())
    except (TypeError, ValueError):
        return None
    return value if value > 0 else None


def _positive_number(value, default=None):
    try:
        number = float(value)
    except (TypeError, ValueError):
        return default
    return number if number >= 0 else default


def _cgroup_v2_cpus(path=Path("/sys/fs/cgroup/cpu.max")):
    try:
        fields = path.read_text().split()
    except OSError:
        return None
    if len(fields) < 2 or fields[0] == "max":
        return None
    quota, period = (_positive_integer(fields[0]), _positive_integer(fields[1]))
    if not quota or not period:
        return None
    return max(1, quota // period)


def _cgroup_v1_cpus(quota_path=Path("/sys/fs/cgroup/cpu/cpu.cfs_quota_us"),
                    period_path=Path("/sys/fs/cgroup/cpu/cpu.cfs_period_us")):
    try:
        quota = int(quota_path.read_text().strip())
        period = int(period_path.read_text().strip())
    except (OSError, ValueError):
        return None
    if quota <= 0 or period <= 0:
        return None
    return max(1, quota // period)


def effective_cpus():
    """CPUs this process should budget for: affinity, cgroup quota, then host count."""
    configured = _positive_integer(os.environ.get("PROOFCI_CPU_BUDGET"))
    if configured:
        return configured
    counts = []
    try:
        counts.append(len(os.sched_getaffinity(0)))
    except (AttributeError, OSError):
        pass
    for detected in (_cgroup_v2_cpus(), _cgroup_v1_cpus()):
        if detected:
            counts.append(detected)
    counts.append(os.cpu_count() or 1)
    return max(1, min(counts))


def default_budget_directory():
    uid = os.getuid() if hasattr(os, "getuid") else 0
    return Path("/tmp") / f"proofci-cpu-budget-{uid}"


def default_admission_timeout():
    return _positive_number(os.environ.get("PROOFCI_CPU_ADMISSION_TIMEOUT"), DEFAULT_ADMISSION_TIMEOUT)


class _ProcessSlots:
    def __init__(self):
        self.condition = threading.Condition()
        self.active = 0


_PROCESS_SLOTS = {}
_PROCESS_SLOTS_LOCK = threading.Lock()


def _process_slots(directory, lanes):
    key = (str(directory), lanes)
    with _PROCESS_SLOTS_LOCK:
        state = _PROCESS_SLOTS.get(key)
        if state is None:
            state = _PROCESS_SLOTS[key] = _ProcessSlots()
        return state


class CpuAdmissionTimeout(TimeoutError):
    """No CPU lane was admitted inside the admission or wall-clock bound."""

    def __init__(self, timeout, deadline_exceeded=False):
        self.timeout = timeout
        self.deadline_exceeded = deadline_exceeded
        if deadline_exceeded:
            message = "the overall wall deadline expired before a CPU lane was available; the command was not started"
        else:
            message = f"no CPU lane became available within {timeout:g} seconds; the command was not started"
        super().__init__(message)


class CpuBudget:
    """An admission limit shared by threads and cooperating verifier processes."""

    def __init__(self, lanes, directory=None):
        if lanes < 1:
            raise ValueError("a CPU budget needs at least one lane")
        self.lanes = lanes
        self.directory = Path(directory) if directory is not None else default_budget_directory()
        self._semaphore = threading.Semaphore(lanes)
        self._local = threading.local()
        self._file_error = False
        self._process = _process_slots(self.directory, lanes)

    def _open_lane_file(self, index):
        path = self.directory / f"lane-{index}.lock"
        return os.open(path, os.O_RDWR | os.O_CREAT, 0o600)

    def _admission_limit(self, timeout, deadline):
        wait = _positive_number(timeout, default_admission_timeout()) if timeout is not None \
            else default_admission_timeout()
        limit = time.monotonic() + wait
        if deadline is not None:
            limit = min(limit, float(deadline))
        deadline_bound = deadline is not None and float(deadline) <= limit
        return limit, deadline_bound, wait

    def _reserve_process_slot(self, limit, deadline_bound, wait):
        with self._process.condition:
            while True:
                remaining = limit - time.monotonic()
                if remaining <= 0:
                    raise CpuAdmissionTimeout(wait, deadline_bound)
                if self._process.active < self.lanes:
                    self._process.active += 1
                    return
                self._process.condition.wait(remaining)

    def _release_process_slot(self):
        with self._process.condition:
            self._process.active -= 1
            self._process.condition.notify()

    def _acquire_file_lane(self, limit, deadline_bound, wait):
        self.directory.mkdir(mode=0o700, parents=True, exist_ok=True)
        start = (os.getpid() + threading.get_ident()) % self.lanes
        while True:
            remaining = limit - time.monotonic()
            if remaining <= 0:
                raise CpuAdmissionTimeout(wait, deadline_bound)
            for offset in range(self.lanes):
                index = (start + offset) % self.lanes
                descriptor = None
                try:
                    descriptor = self._open_lane_file(index)
                    fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    return descriptor
                except BlockingIOError:
                    if descriptor is not None:
                        os.close(descriptor)
                except OSError:
                    if descriptor is not None:
                        os.close(descriptor)
                    raise
            time.sleep(min(0.02, max(0.0, limit - time.monotonic())))

    def _acquire_fallback_lane(self, limit, deadline_bound, wait):
        remaining = limit - time.monotonic()
        if remaining <= 0 or not self._semaphore.acquire(timeout=remaining):
            raise CpuAdmissionTimeout(wait, deadline_bound)

    def _acquire(self, timeout=None, deadline=None):
        limit, deadline_bound, wait = self._admission_limit(timeout, deadline)
        self._reserve_process_slot(limit, deadline_bound, wait)
        try:
            if fcntl is None or self._file_error:
                self._acquire_fallback_lane(limit, deadline_bound, wait)
                return None
            try:
                return self._acquire_file_lane(limit, deadline_bound, wait)
            except CpuAdmissionTimeout:
                raise
            except OSError:
                self._file_error = True
                self._acquire_fallback_lane(limit, deadline_bound, wait)
                return None
        except BaseException:
            self._release_process_slot()
            raise

    def _release(self, descriptor):
        try:
            if descriptor is None:
                self._semaphore.release()
            else:
                try:
                    fcntl.flock(descriptor, fcntl.LOCK_UN)
                finally:
                    os.close(descriptor)
        finally:
            self._release_process_slot()

    @contextmanager
    def lane(self, timeout=None, deadline=None):
        depth = getattr(self._local, "depth", 0)
        if depth:
            self._local.depth = depth + 1
            try:
                yield
            finally:
                self._local.depth = depth
            return
        descriptor = (self._acquire() if timeout is None and deadline is None
                      else self._acquire(timeout=timeout, deadline=deadline))
        self._local.depth = 1
        try:
            yield
        finally:
            self._local.depth = 0
            self._release(descriptor)


_BUDGET = None
_BUDGET_LOCK = threading.Lock()


def default_budget():
    global _BUDGET
    if _BUDGET is None:
        with _BUDGET_LOCK:
            if _BUDGET is None:
                _BUDGET = CpuBudget(effective_cpus())
    return _BUDGET


def reset_default_budget_for_tests():
    global _BUDGET
    with _BUDGET_LOCK:
        _BUDGET = None


@contextmanager
def cpu_lane(timeout=None, deadline=None):
    with default_budget().lane(timeout=timeout, deadline=deadline):
        yield
