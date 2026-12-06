"""Run untrusted-input tools inside a bubblewrap sandbox.

The verifier process itself never executes code derived from the pull request.
Charon/rustc, Aeneas and Lean see the candidate only inside a sandbox with no
network, a read-only root, a fresh /tmp, and write access to one directory.
"""

import os
import shutil
import signal
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from . import resources

MAX_OUTPUT = 4 * 1024 * 1024
CPU_HEAVY_TOOLS = {"aeneas", "charon", "lake", "lean", "leanexport", "nanoda_bin", "node"}


class SandboxUnavailable(RuntimeError):
    pass


@dataclass
class Result:
    status: int
    output: str
    timed_out: bool = False
    queued: bool = False
    deadline_exceeded: bool = False
    output_complete: bool = True


def bwrap():
    path = os.environ.get("PROOFCI_BWRAP") or shutil.which("bwrap")
    if not path:
        raise SandboxUnavailable("bubblewrap (bwrap) is required")
    return path


def _cpu_heavy(argv):
    return bool(argv) and Path(argv[0]).name in CPU_HEAVY_TOOLS


def _queued_result(error):
    return Result(124, str(error), True, queued=True,
                  deadline_exceeded=error.deadline_exceeded, output_complete=False)


def _deadline_result():
    return Result(124, "the overall wall deadline expired before the command started", True,
                  queued=True, deadline_exceeded=True, output_complete=False)


def _captured_result(status, raw, timed_out):
    data = raw or b""
    complete = not timed_out and len(data) <= MAX_OUTPUT
    return Result(status, data[-MAX_OUTPUT:].decode("utf-8", "replace"), timed_out,
                  output_complete=complete)


def run(argv, *, writable, cwd, readable=(), binds=(), env=None, timeout=600, network=False,
        stdout_path=None, deadline=None, admission_timeout=None, priority=False):
    """Run `argv` with only `writable` directories writable and no network.

    `readable` paths are re-bound read-only (needed for paths under /tmp,
    which the sandbox replaces with an empty tmpfs). `binds` are (source,
    destination) pairs mounted read-only, for placing a directory inside a
    tree that is itself read-only; the destination must already exist.
    `network` keeps the host network (only for downloading dependencies).
    `timeout` is execution time after admission. `deadline` is an absolute
    monotonic wall deadline shared by admission and execution. `priority` is
    only for verdict-critical work whose deadline cannot absorb compiler
    queueing; it uses the bounded latency-critical CPU lane."""
    if _cpu_heavy(argv) and deadline is not None and float(deadline) <= time.monotonic():
        return _deadline_result()
    base_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": "/tmp/home",
        "LC_ALL": "C.UTF-8",
        "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", ""),
        "RUSTUP_TOOLCHAIN": os.environ.get("RUSTUP_TOOLCHAIN", ""),
    }
    base_env.update(env or {})
    args = [
        bwrap(), "--die-with-parent", "--new-session", "--unshare-all",
        *(["--share-net"] if network else []),
        "--ro-bind", "/", "/",
        "--tmpfs", "/tmp", "--dir", "/tmp/home",
        "--dev", "/dev", "--proc", "/proc",
        "--clearenv",
    ]
    for path in readable:
        args += ["--ro-bind", str(path), str(path)]
    for source, destination in binds:
        args += ["--ro-bind", str(source), str(destination)]
    for path in writable:
        args += ["--bind", str(path), str(path)]
    for key, value in base_env.items():
        if value:
            args += ["--setenv", key, value]
    args += ["--chdir", str(cwd), "--", *map(str, argv)]
    if stdout_path is None:
        stdout_target = subprocess.PIPE
        stderr_target = subprocess.STDOUT
        close_target = None
    else:
        stdout_target = open(stdout_path, "wb")
        stderr_target = subprocess.PIPE
        close_target = stdout_target

    def invoke(execution_timeout):
        process = subprocess.Popen(
            args, stdout=stdout_target, stderr=stderr_target, stdin=subprocess.DEVNULL,
            start_new_session=True,
        )
        try:
            out, err = process.communicate(timeout=execution_timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            out, err = process.communicate()
            timed_out = True
        return process, out, err, timed_out

    try:
        if _cpu_heavy(argv):
            wait = timeout if admission_timeout is None else admission_timeout
            try:
                lane_kwargs = {"timeout": wait, "deadline": deadline}
                if priority:
                    lane_kwargs["priority"] = True
                with resources.cpu_lane(**lane_kwargs):
                    execution_timeout = timeout
                    expired = False
                    if deadline is not None:
                        remaining = float(deadline) - time.monotonic()
                        expired = remaining <= 0
                        if not expired:
                            execution_timeout = min(timeout, remaining)
                    if expired:
                        result = _deadline_result()
                    else:
                        process, out, err, timed_out = invoke(execution_timeout)
                        raw = err if stdout_path is not None else out
                        result = _captured_result(process.returncode if not timed_out else 124, raw, timed_out)
            except resources.CpuAdmissionTimeout as error:
                result = _queued_result(error)
        else:
            process, out, err, timed_out = invoke(timeout)
            raw = err if stdout_path is not None else out
            result = _captured_result(process.returncode if not timed_out else 124, raw, timed_out)
    finally:
        if close_target is not None:
            close_target.close()
    return result
