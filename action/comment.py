"""Publish the untrusted ProofCI report as one updatable PR comment."""

import json
import os
import re
import urllib.parse
import urllib.request
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proofci.summary import comment, comment_marker


def request(method, url, token, payload=None, with_headers=False):
    body = None if payload is None else json.dumps(payload).encode()
    req = urllib.request.Request(url, data=body, method=method, headers={
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "Content-Type": "application/json",
    })
    with urllib.request.urlopen(req, timeout=30) as response:
        result = json.load(response)
        return (result, response.headers) if with_headers else result


def main():
    token = os.environ["GH_TOKEN"]
    api = os.environ.get("API_URL", "https://api.github.com")
    repo = urllib.parse.quote(os.environ["REPOSITORY"], safe="/")
    number = os.environ["PR_NUMBER"]
    report = json.loads(Path(os.environ["REPORT"]).read_text())
    marker = comment_marker(os.environ.get("PROOFCI_PATH", "."))
    summary_url = (f"{os.environ['SERVER_URL']}/{os.environ['REPOSITORY']}"
                   f"/actions/runs/{os.environ['RUN_ID']}")
    trusted = {
        "base": os.environ.get("BASE_SHA"),
        "head": os.environ.get("HEAD_SHA"),
        "image": os.environ.get("IMAGE_DIGEST") or os.environ.get("IMAGE"),
        "path": os.environ.get("PROOFCI_PATH") or ".",
        "policy": os.environ.get("PROOFCI_POLICY") or "base",
        "image_provenance": os.environ.get("IMAGE_PROVENANCE") or "unknown",
        "policy_approved": os.environ.get("PROOFCI_POLICY_APPROVED") == "true",
    }
    body = comment(report, summary_url, marker, trusted)
    base = f"{api}/repos/{repo}/issues/{number}/comments"
    existing = None
    if os.environ.get("DEFAULT_TOKEN") == "true":
        identity = "github-actions[bot]"
    else:
        identity = request("GET", f"{api}/user", token).get("login")
    url = base + "?per_page=100"
    for _ in range(50):
        page, headers = request("GET", url, token, with_headers=True)
        existing = next((item for item in page
                         if marker in item.get("body", "")
                         and item.get("user", {}).get("login") == identity), None)
        if existing:
            break
        match = re.search(r"<([^>]+)>;\s*rel=\"next\"", headers.get("Link", ""))
        if not match:
            break
        url = match.group(1)
    if existing:
        request("PATCH", f"{base}/{existing['id']}", token, {"body": body})
    else:
        request("POST", base, token, {"body": body})


if __name__ == "__main__":
    main()
