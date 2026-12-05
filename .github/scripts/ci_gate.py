"""Fail closed unless CI's expected jobs passed.

The core, tail and image matrices run on both toolchain paths: against
the published base on the fast path, or the run-staged base on the cold path.
The cold aggregate is skipped only when the published base was already
available. Anything else — failure, cancellation, or the wrong cold-path
state — is not a passing CI run.
"""

import os

SUCCESS = "success"
SKIPPED = "skipped"


def problem(unit, plan, cached, scenarios, scenarios_tail, image_tests, action_tests, toolchain):
    if unit != SUCCESS:
        return f"unit result is {unit!r}"
    if plan != SUCCESS:
        return f"plan result is {plan!r}"
    if scenarios != SUCCESS:
        return f"scenarios result is {scenarios!r}"
    if scenarios_tail != SUCCESS:
        return f"tail scenarios result is {scenarios_tail!r}"
    if image_tests != SUCCESS:
        return f"image tests result is {image_tests!r}"
    if action_tests != SUCCESS:
        return f"action tests result is {action_tests!r}"
    if cached == "true":
        if toolchain != SKIPPED:
            return f"cold-path toolchain result is {toolchain!r}, not skipped"
        return None
    if cached == "false":
        if toolchain != SUCCESS:
            return f"cold-path toolchain result is {toolchain!r}"
        return None
    return f"plan did not classify the toolchain path (cached is {cached!r})"


def path_for(cached):
    return "published-base" if cached == "true" else "staged-toolchain"


def main(env=None):
    env = os.environ if env is None else env
    values = {name: env.get(name, "") for name in ("UNIT", "PLAN", "CACHED", "SCENARIOS", "SCENARIOS_TAIL", "IMAGE_TESTS", "ACTION_TESTS", "TOOLCHAIN")}
    print("unit={UNIT} plan={PLAN} cached={CACHED} scenarios={SCENARIOS} tail_scenarios={SCENARIOS_TAIL} image_tests={IMAGE_TESTS} action_tests={ACTION_TESTS} toolchain={TOOLCHAIN}".format(**values))
    reason = problem(values["UNIT"], values["PLAN"], values["CACHED"], values["SCENARIOS"], values["SCENARIOS_TAIL"], values["IMAGE_TESTS"], values["ACTION_TESTS"], values["TOOLCHAIN"])
    if reason:
        print("PROOFCI_CI_AGGREGATE_FAILED " + reason)
        return 1
    print(f"PROOFCI_CI_AGGREGATE_OK path={path_for(values['CACHED'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
