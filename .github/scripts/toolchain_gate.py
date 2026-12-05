"""Fail closed unless every cold-toolchain job passed."""

import os

SUCCESS = "success"


def problem(build, measure, scenarios, image_tests, action_tests):
    for name, result in (
        ("toolchain build", build),
        ("image measurement", measure),
        ("scenarios", scenarios),
        ("image tests", image_tests),
        ("action tests", action_tests),
    ):
        if result != SUCCESS:
            return f"{name} result is {result!r}"
    return None


def main(env=None):
    env = os.environ if env is None else env
    values = {name: env.get(name, "") for name in ("BUILD", "MEASURE", "SCENARIOS", "IMAGE_TESTS", "ACTION_TESTS")}
    print("build={BUILD} measure={MEASURE} scenarios={SCENARIOS} image_tests={IMAGE_TESTS} action_tests={ACTION_TESTS}".format(**values))
    reason = problem(values["BUILD"], values["MEASURE"], values["SCENARIOS"], values["IMAGE_TESTS"], values["ACTION_TESTS"])
    if reason:
        print("PROOFCI_TOOLCHAIN_AGGREGATE_FAILED " + reason)
        return 1
    print("PROOFCI_TOOLCHAIN_AGGREGATE_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
