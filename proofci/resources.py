"""Effective CPU detection and admission for heavyweight verifier tools."""

import itertools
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
        self.active_regular = 0
        self.active_priority = 0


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
    """An admission limit shared by threads and cooperating verifier processes.

    Regular heavyweight work uses `lanes` shared lanes. Work admitted with
    `priority=True` may use those lanes plus one additional latency-critical
    lane, so long-running compiler traffic cannot occupy every regular lane
    and starve verdict-critical work outright. Admission is first-come,
    first-served within each class across threads and cooperating processes,
    so a finished holder requeues behind existing waiters instead of
    reacquiring ahead of them. Both classes remain bounded across processes.
    """

    def __init__(self, lanes, directory=None):
        if lanes < 1:
            raise ValueError("a CPU budget needs at least one lane")
        self.lanes = lanes
        self.directory = Path(directory) if directory is not None else default_budget_directory()
        self._semaphore = threading.Semaphore(lanes)
        self._priority_semaphore = threading.Semaphore(lanes + 1)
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

    def _reserve_process_slot(self, limit, deadline_bound, wait, priority=False):
        with self._process.condition:
            while True:
                remaining = limit - time.monotonic()
                if remaining <= 0:
                    raise CpuAdmissionTimeout(wait, deadline_bound)
                active = self._process.active_regular + self._process.active_priority
                if priority:
                    if active < self.lanes + 1:
                        self._process.active_priority += 1
                        return
                elif self._process.active_regular < self.lanes and active < self.lanes + 1:
                    self._process.active_regular += 1
                    return
                self._process.condition.wait(remaining)

    def _release_process_slot(self, priority=False):
        with self._process.condition:
            if priority:
                self._process.active_priority -= 1
            else:
                self._process.active_regular -= 1
            self._process.condition.notify_all()

    _ticket_counter = itertools.count()

    def _create_admission_ticket(self, priority):
        stamp = time.monotonic_ns()
        identity = (f"{stamp:020d}-{'p' if priority else 'r'}-{os.getpid()}-"
                    f"{threading.get_ident()}-{next(self._ticket_counter)}")
        pending = self.directory / f".pending-{identity}"
        path = self.directory / f"ticket-{identity}"
        descriptor = os.open(pending, os.O_RDWR | os.O_CREAT | os.O_EXCL, 0o600)
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
            os.rename(pending, path)
            return path, descriptor
        except BaseException:
            try:
                os.close(descriptor)
            finally:
                for stale in (pending, path):
                    try:
                        stale.unlink()
                    except FileNotFoundError:
                        pass
            raise

    def _discard_admission_ticket(self, path, descriptor):
        try:
            path.unlink()
        except FileNotFoundError:
            pass
        os.close(descriptor)

    def _oldest_ticket(self, priority):
        """The oldest live ticket in this admission class, or None.

        A waiter keeps its ticket locked until it is admitted, times out, or
        dies. A process death releases that lock, so an unlocked ticket is
        stale and can be removed without ever skipping a live waiter.
        """
        kind = "p" if priority else "r"
        try:
            entries = list(self.directory.iterdir())
        except FileNotFoundError:
            return None
        candidates = []
        for path in entries:
            parts = path.name.split("-", 3)
            if len(parts) != 4 or parts[0] != "ticket" or parts[2] != kind:
                continue
            try:
                candidates.append((int(parts[1]), path.name))
            except ValueError:
                continue
        for _, name in sorted(candidates):
            path = self.directory / name
            probe = None
            try:
                probe = os.open(path, os.O_RDWR)
                fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return name
            except FileNotFoundError:
                continue
            else:
                try:
                    path.unlink()
                except FileNotFoundError:
                    pass
            finally:
                if probe is not None:
                    os.close(probe)
        return None

    def _acquire_file_lane(self, limit, deadline_bound, wait, priority=False):
        self.directory.mkdir(mode=0o700, parents=True, exist_ok=True)
        start = (os.getpid() + threading.get_ident()) % self.lanes
        regular = [(start + offset) % self.lanes for offset in range(self.lanes)]
        indexes = [self.lanes, *regular] if priority else regular
        ticket_path, ticket_descriptor = self._create_admission_ticket(priority)
        ticket_open = True
        try:
            while True:
                remaining = limit - time.monotonic()
                if remaining <= 0:
                    raise CpuAdmissionTimeout(wait, deadline_bound)
                if self._oldest_ticket(priority) == ticket_path.name:
                    for index in indexes:
                        descriptor = None
                        try:
                            descriptor = self._open_lane_file(index)
                            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
                            self._discard_admission_ticket(ticket_path, ticket_descriptor)
                            ticket_open = False
                            return descriptor
                        except BlockingIOError:
                            if descriptor is not None:
                                os.close(descriptor)
                        except OSError:
                            if descriptor is not None:
                                os.close(descriptor)
                            raise
                time.sleep(min(0.002, max(0.0, limit - time.monotonic())))
        finally:
            if ticket_open:
                self._discard_admission_ticket(ticket_path, ticket_descriptor)

    def _acquire_fallback_lane(self, limit, deadline_bound, wait, priority=False):
        semaphore = self._priority_semaphore if priority else self._semaphore
        remaining = limit - time.monotonic()
        if remaining <= 0 or not semaphore.acquire(timeout=remaining):
            raise CpuAdmissionTimeout(wait, deadline_bound)

    def _acquire(self, timeout=None, deadline=None, priority=False):
        limit, deadline_bound, wait = self._admission_limit(timeout, deadline)
        if fcntl is not None and not self._file_error:
            try:
                descriptor = self._acquire_file_lane(limit, deadline_bound, wait, priority=priority)
            except CpuAdmissionTimeout:
                raise
            except BlockingIOError:
                raise CpuAdmissionTimeout(wait, deadline_bound) from None
            except OSError:
                self._file_error = True
            else:
                # A fallback holder can already occupy this process's capacity.
                # Reserve after FIFO admission so new arrivals cannot bypass the queue.
                try:
                    self._reserve_process_slot(limit, deadline_bound, wait, priority=priority)
                except BaseException:
                    os.close(descriptor)
                    raise
                return descriptor, priority
        self._reserve_process_slot(limit, deadline_bound, wait, priority=priority)
        try:
            self._acquire_fallback_lane(limit, deadline_bound, wait, priority=priority)
            return None, priority
        except BaseException:
            self._release_process_slot(priority)
            raise

    def _release(self, acquired):
        descriptor, priority = acquired
        try:
            if descriptor is None:
                semaphore = self._priority_semaphore if priority else self._semaphore
                semaphore.release()
            else:
                try:
                    fcntl.flock(descriptor, fcntl.LOCK_UN)
                finally:
                    os.close(descriptor)
        finally:
            self._release_process_slot(priority)

    @contextmanager
    def lane(self, timeout=None, deadline=None, priority=False):
        depth = getattr(self._local, "depth", 0)
        if depth:
            self._local.depth = depth + 1
            try:
                yield
            finally:
                self._local.depth = depth
            return
        descriptor = self._acquire(timeout=timeout, deadline=deadline, priority=priority)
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
def cpu_lane(timeout=None, deadline=None, priority=False):
    with default_budget().lane(timeout=timeout, deadline=deadline, priority=priority):
        yield
