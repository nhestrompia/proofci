"""Run untrusted-input tools inside a bubblewrap sandbox.

The verifier process itself never executes code derived from the pull request.
Charon/rustc, Aeneas and Lean see the candidate only inside a sandbox with no
network, a read-only root, a fresh /tmp, and write access to one directory.
"""

import os
import shutil
import signal
import subprocess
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


def bwrap():
    path = os.environ.get("PROOFCI_BWRAP") or shutil.which("bwrap")
    if not path:
        raise SandboxUnavailable("bubblewrap (bwrap) is required")
    return path


def _cpu_heavy(argv):
    return bool(argv) and Path(argv[0]).name in CPU_HEAVY_TOOLS


def run(argv, *, writable, cwd, readable=(), binds=(), env=None, timeout=600, network=False,
        stdout_path=None):
    """Run `argv` with only `writable` directories writable and no network.

    `readable` paths are re-bound read-only (needed for paths under /tmp,
    which the sandbox replaces with an empty tmpfs). `binds` are (source,
    destination) pairs mounted read-only, for placing a directory inside a
    tree that is itself read-only; the destination must already exist.
    `network` keeps the host network (only for downloading dependencies)."""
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
    def invoke():
        process = subprocess.Popen(
            args, stdout=stdout_target, stderr=stderr_target, stdin=subprocess.DEVNULL,
            start_new_session=True,
        )
        try:
            out, err = process.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            out, err = process.communicate()
            timed_out = True
        return process, out, err, timed_out

    try:
        if _cpu_heavy(argv):
            with resources.cpu_lane():
                process, out, err, timed_out = invoke()
        else:
            process, out, err, timed_out = invoke()
    finally:
        if close_target is not None:
            close_target.close()
    raw = err if stdout_path is not None else out
    text = (raw or b"")[-MAX_OUTPUT:].decode("utf-8", "replace")
    return Result(process.returncode if not timed_out else 124, text, timed_out)
