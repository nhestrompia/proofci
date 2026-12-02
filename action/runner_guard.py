"""Refuse to run on a runner that isn't GitHub-hosted.

The action relaxes AppArmor on the runner and starts the toolchain container
without Docker's AppArmor profile and with /proc unmasked (see SECURITY.md).
That is acceptable only on an ephemeral GitHub-hosted VM; a self-hosted runner
must opt in explicitly with the `allow-self-hosted` input.
"""

import os
import sys


def refusal(env):
    """The error to stop with, or None when the action may run."""
    runner = env.get("RUNNER_ENVIRONMENT", "")
    if runner == "github-hosted":
        return None
    if env.get("ALLOW_SELF_HOSTED", "").strip().lower() == "true":
        return None
    shown = runner or "unknown (RUNNER_ENVIRONMENT is not set)"
    return (
        f"ProofCI runs only on GitHub-hosted runners; this runner is {shown}. "
        "The action relaxes AppArmor and runs the toolchain container without Docker's AppArmor "
        "profile and with /proc unmasked, which is safe only on an ephemeral VM (see SECURITY.md). "
        "To run on a self-hosted runner anyway, set `allow-self-hosted: true` on the ProofCI step."
    )


def main():
    reason = refusal(os.environ)
    if reason:
        print(f"::error::{reason}")
        return 1
    if os.environ.get("RUNNER_ENVIRONMENT", "") != "github-hosted":
        print("::warning::ProofCI is running on a self-hosted runner (allow-self-hosted: true); see SECURITY.md.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
