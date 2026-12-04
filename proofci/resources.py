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


def _positive_integer(text):
    try:
        value = int(str(text).strip())
    except (TypeError, ValueError):
        return None
    return value if value > 0 else None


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

    def _open_lane_file(self, index):
        path = self.directory / f"lane-{index}.lock"
        return os.open(path, os.O_RDWR | os.O_CREAT, 0o600)

    def _acquire_file_lane(self):
        self.directory.mkdir(mode=0o700, parents=True, exist_ok=True)
        start = (os.getpid() + threading.get_ident()) % self.lanes
        while True:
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
            time.sleep(0.02)

    def _acquire(self):
        if fcntl is None or self._file_error:
            self._semaphore.acquire()
            return None
        try:
            return self._acquire_file_lane()
        except OSError:
            self._file_error = True
            self._semaphore.acquire()
            return None

    def _release(self, descriptor):
        if descriptor is None:
            self._semaphore.release()
            return
        try:
            fcntl.flock(descriptor, fcntl.LOCK_UN)
        finally:
            os.close(descriptor)

    @contextmanager
    def lane(self):
        depth = getattr(self._local, "depth", 0)
        if depth:
            self._local.depth = depth + 1
            try:
                yield
            finally:
                self._local.depth = depth
            return
        descriptor = self._acquire()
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
def cpu_lane():
    with default_budget().lane():
        yield
