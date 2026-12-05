"""Enable Docker's containerd image store on an ephemeral CI runner.

The action already refuses ordinary self-hosted runners: GitHub-hosted runners
are single-use VMs, and explicit self-hosted use is an opt-in escape hatch.
This helper changes only runner-local Docker state. It preserves unrelated
daemon settings and fails closed when the daemon cannot be reconfigured.
"""

import json
import subprocess
import sys
import time

DAEMON_JSON = "/etc/docker/daemon.json"
WAIT_SECONDS = 15


def run(command, *, input_text=None, check=False):
    return subprocess.run(command, input=input_text, text=True, capture_output=True, check=check)


def merged_config(existing):
    """Return daemon JSON with the containerd snapshotter feature enabled."""
    if existing.strip():
        try:
            config = json.loads(existing)
        except json.JSONDecodeError as error:
            raise ValueError(f"/etc/docker/daemon.json is not valid JSON: {error}") from error
        if not isinstance(config, dict):
            raise ValueError("/etc/docker/daemon.json is not a JSON object")
    else:
        config = {}
    features = config.setdefault("features", {})
    if not isinstance(features, dict):
        raise ValueError("/etc/docker/daemon.json has a non-object 'features' setting")
    features["containerd-snapshotter"] = True
    return json.dumps(config, separators=(",", ":"), sort_keys=True) + "\n"


def containerd_active():
    result = run(["docker", "info", "--format", "{{json .DriverStatus}}"])
    return result.returncode == 0 and "io.containerd.snapshotter.v1" in result.stdout


def read_daemon_json():
    result = run(["sudo", "-n", "cat", DAEMON_JSON])
    if result.returncode == 0:
        return result.stdout
    return ""


def enable():
    """Enable and activate the containerd image store, or return nonzero."""
    if containerd_active():
        print("Docker already uses the containerd image store.")
        return 0
    try:
        payload = merged_config(read_daemon_json())
    except (OSError, ValueError) as error:
        print(f"containerd setup unsupported: {error}")
        return 3
    if run(["sudo", "-n", "tee", DAEMON_JSON], input_text=payload).returncode != 0:
        print("containerd setup unsupported: cannot write /etc/docker/daemon.json")
        return 3
    # Docker consumes the daemon setting only when its daemon starts. Restarting
    # containerd first also matches the fresh-runner configuration measured for
    # this delivery path and avoids keeping a stale containerd shim configuration.
    run(["sudo", "-n", "systemctl", "restart", "containerd"])
    if run(["sudo", "-n", "systemctl", "restart", "docker"]).returncode != 0:
        print("containerd setup unsupported: cannot restart Docker")
        return 3
    deadline = time.monotonic() + WAIT_SECONDS
    while time.monotonic() < deadline:
        if containerd_active():
            print("Docker uses the containerd image store.")
            return 0
        time.sleep(0.25)
    print("containerd setup unsupported: Docker did not activate the containerd image store")
    return 3


if __name__ == "__main__":
    sys.exit(enable())
