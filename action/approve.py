"""Read a generated report and query reviews without touching the PR checkout."""

import json
import os
import sys
from pathlib import Path

import run


def main():
    report_env = os.environ.get("REPORT")
    report_path = Path(report_env) if report_env else None
    report = json.loads(report_path.read_text()) if report_path and report_path.is_file() else {}
    approver = None
    if report.get("policy_changes"):
        approver = run.approved_on(os.environ["HEAD_SHA"], report.get("policy_approvers"))
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        output.write(f"approved={'true' if approver else 'false'}\n")
        if approver:
            output.write(f"approver={approver}\n")


if __name__ == "__main__":
    main()
