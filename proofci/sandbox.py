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

MAX_OUTPUT = 4 * 1024 * 1024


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


def run(argv, *, writable, cwd, readable=(), binds=(), env=None, timeout=600, network=False,
        stdout_path=None):
    """Run `argv` with only `writable` directories writable and no network.

    `readable` paths are re-bound read-only (needed for paths under /tmp,
    which the sandbox replaces with an empty tmpfs). `binds` are (source,
    destination) pairs mounted read-only, for placing a directory inside a
    tree that is itself read-only; the destination must already exist.
    `network` keeps the host network (only for downloading dependencies).
    With `stdout_path`, standard output is written to that file instead of
    the bounded result text; standard error is still captured. The path must
    be inside one of the writable directories."""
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
    output_file = open(stdout_path, "wb") if stdout_path is not None else None
    try:
        process = subprocess.Popen(
            args, stdout=output_file or subprocess.PIPE,
            stderr=subprocess.PIPE if output_file else subprocess.STDOUT,
            stdin=subprocess.DEVNULL, start_new_session=True,
        )
        try:
            out, err = process.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            out, err = process.communicate()
            timed_out = True
    finally:
        if output_file:
            output_file.close()
    data = err if output_file else out
    text = (data or b"")[-MAX_OUTPUT:].decode("utf-8", "replace")
    return Result(process.returncode if not timed_out else 124, text, timed_out)
