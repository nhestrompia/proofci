"""Fail closed unless CI's expected jobs passed.

Exactly one container architecture path runs: the sharded fast path when the
pinned base image is published, or the unsharded slow path when it is not. The
other job is skipped. Anything else — failure, cancellation, both paths, or no
path — is not a passing CI run.
"""

import os

SUCCESS = "success"
SKIPPED = "skipped"


def problem(unit, plan, cached, scenarios, image_tests, toolchain):
    if unit != SUCCESS:
        return f"unit result is {unit!r}"
    if plan != SUCCESS:
        return f"plan result is {plan!r}"
    if cached == "true":
        if scenarios != SUCCESS:
            return f"fast-path scenarios result is {scenarios!r}"
        if image_tests != SUCCESS:
            return f"fast-path image tests result is {image_tests!r}"
        if toolchain != SKIPPED:
            return f"slow-path toolchain result is {toolchain!r}, not skipped"
        return None
    if cached == "false":
        if scenarios != SKIPPED:
            return f"fast-path scenarios result is {scenarios!r}, not skipped"
        if image_tests != SKIPPED:
            return f"fast-path image tests result is {image_tests!r}, not skipped"
        if toolchain != SUCCESS:
            return f"slow-path toolchain result is {toolchain!r}"
        return None
    return f"plan did not classify the toolchain path (cached is {cached!r})"


def path_for(cached):
    return "scenarios" if cached == "true" else "toolchain"


def main(env=None):
    env = os.environ if env is None else env
    values = {name: env.get(name, "") for name in ("UNIT", "PLAN", "CACHED", "SCENARIOS", "IMAGE_TESTS", "TOOLCHAIN")}
    print("unit={UNIT} plan={PLAN} cached={CACHED} scenarios={SCENARIOS} image_tests={IMAGE_TESTS} toolchain={TOOLCHAIN}".format(**values))
    reason = problem(values["UNIT"], values["PLAN"], values["CACHED"], values["SCENARIOS"], values["IMAGE_TESTS"], values["TOOLCHAIN"])
    if reason:
        print("PROOFCI_CI_AGGREGATE_FAILED " + reason)
        return 1
    print(f"PROOFCI_CI_AGGREGATE_OK path={path_for(values['CACHED'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
