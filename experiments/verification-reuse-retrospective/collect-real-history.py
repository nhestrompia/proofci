#!/usr/bin/env python3
"""Collect and verify frozen PR file lists for the retrospective.

This generator is intentionally separate from analyze.py: it uses the network and
throwaway upstream git clones to freeze evidence. The analyzer itself remains
offline and read-only in --check mode.
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import tempfile
import urllib.parse
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FILE_KEYS = ("additions", "changes", "deletions", "filename", "previous_filename", "sha", "status")


def run(args, cwd=None, check=True):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and result.returncode != 0:
        raise RuntimeError(f"{' '.join(args)} failed: {result.stderr.strip()}")
    return result


def gh_api(path):
    result = run(["gh", "api", path])
    return json.loads(result.stdout)


def gh_text(path):
    return run(["gh", "api", path]).stdout


def normalized_file(entry):
    return {key: entry[key] for key in FILE_KEYS if key in entry}


def pr_files(repo, pr):
    files = []
    page_urls = []
    truncated = False
    for page in range(1, 51):
        url = f"repos/{repo}/pulls/{pr}/files?per_page=100&page={page}"
        page_urls.append("https://api.github.com/" + url)
        batch = gh_api(url)
        if not batch:
            break
        files.extend(batch)
        if len(batch) < 100:
            break
    else:
        truncated = True
    return [normalized_file(x) for x in files], page_urls, truncated


class RepoVerifier:
    def __init__(self, checkout_root):
        self.checkout_root = Path(checkout_root)
        self.repos = {}

    def clone(self, repo):
        if repo in self.repos:
            return self.repos[repo]
        dest = self.checkout_root / repo.replace("/", "__")
        run([
            "git", "clone", "--filter=blob:none", "--no-checkout", "--quiet",
            f"https://github.com/{repo}.git", str(dest)
        ])
        self.repos[repo] = dest
        return dest

    def have(self, path, sha):
        return run(["git", "-C", str(path), "cat-file", "-e", sha], check=False).returncode == 0

    def ensure_commit(self, path, sha, repo, pr=None, is_head=False):
        if self.have(path, sha):
            return True, "present"
        if is_head and pr is not None:
            ref = f"refs/pull/{pr}/head:refs/remotes/retrospective-pr/{pr}"
            if run(["git", "-C", str(path), "fetch", "--quiet", "origin", ref], check=False).returncode == 0 and self.have(path, sha):
                return True, "pull-ref"
        if run(["git", "-C", str(path), "fetch", "--quiet", "origin", sha], check=False).returncode == 0 and self.have(path, sha):
            return True, "sha-fetch"
        return False, "missing"

    def diff_count(self, repo, pr, base_sha, head_sha):
        try:
            path = self.clone(repo)
            base_ok, base_method = self.ensure_commit(path, base_sha, repo, pr, is_head=False)
            head_ok, head_method = self.ensure_commit(path, head_sha, repo, pr, is_head=True)
            if not (base_ok and head_ok):
                return {"ok": False, "error": f"missing revision base={base_method} head={head_method}"}
            merge_base_result = run(["git", "-C", str(path), "merge-base", base_sha, head_sha], check=False)
            if merge_base_result.returncode != 0:
                return {"ok": False, "error": "no merge base at frozen revisions"}
            merge_base = merge_base_result.stdout.strip()
            diff = run(["git", "-C", str(path), "diff", "--name-status", "--find-renames", merge_base, head_sha], check=False)
            if diff.returncode != 0:
                return {"ok": False, "error": diff.stderr.strip()}
            lines = [line for line in diff.stdout.splitlines() if line.strip()]
            return {
                "ok": True,
                "entries": len(lines),
                "merge_base": merge_base,
                "method": "git diff --name-status --find-renames <merge-base(base,head)> <head> in a disposable --filter=blob:none clone",
            }
        except Exception as exc:  # network or local git failure means unverified, never a hit
            return {"ok": False, "error": str(exc)}


def verify_consecutive_with_search(repo, selected, cutoff):
    """Cross-check top merged PRs with GitHub's merged-date search index."""
    if not selected:
        return {"consecutive_verified": False, "error": "empty selection"}
    start_date = selected[-1]["merged_at"][:10]
    end_date = cutoff[:10]
    query = f"repo:{repo} is:pr is:merged merged:{start_date}..{end_date}"
    items = []
    urls = []
    for page in range(1, 11):
        url = "search/issues?" + urllib.parse.urlencode({"q": query, "per_page": 100, "page": page})
        urls.append("https://api.github.com/" + url)
        data = gh_api(url)
        items.extend(data.get("items", []))
        if len(items) >= data.get("total_count", 0) or not data.get("items"):
            break
    eligible = []
    for item in items:
        merged_at = item.get("pull_request", {}).get("merged_at")
        if merged_at and merged_at <= cutoff:
            eligible.append({"number": item["number"], "merged_at": merged_at})
    eligible.sort(key=lambda x: (x["merged_at"], x["number"]), reverse=True)
    expected = [x["number"] for x in selected]
    actual = [x["number"] for x in eligible[: len(expected)]]
    return {
        "consecutive_verified": actual == expected,
        "merged_date_search_query": query,
        "merged_date_search_urls": urls,
        "merged_date_search_count": len(eligible),
        "expected_top_window": expected,
        "verified_top_window": actual,
    }


def fetch_pr(repo, pr):
    detail_url = f"repos/{repo}/pulls/{pr}"
    detail = gh_api(detail_url)
    files, file_page_urls, page_truncated = pr_files(repo, pr)
    return detail, files, {
        "detail": "https://api.github.com/" + detail_url,
        "file_pages": file_page_urls,
        "html": f"https://github.com/{repo}/pull/{pr}",
        "file_page_truncated_after_5000": page_truncated,
    }


def completeness(detail, files, git_diff, sources, expected_base_sha=None, expected_head_sha=None):
    entries = len(files)
    api_count = detail.get("changed_files")
    out = {
        "api_changed_files": api_count if isinstance(api_count, int) else -1,
        "manifest_entries": entries,
        "git_diff_entries": git_diff.get("entries", -1) if git_diff else -1,
        "verified_at_revisions": bool(git_diff and git_diff.get("ok")),
        "verification_method": git_diff.get("method") if git_diff and git_diff.get("ok") else "frozen-revision git verification unavailable",
        "source_urls": sources,
    }
    issues = []
    if expected_base_sha and detail.get("base", {}).get("sha") != expected_base_sha:
        issues.append(f"PR detail base {detail.get('base', {}).get('sha')} does not match frozen base {expected_base_sha}")
    if expected_head_sha and detail.get("head", {}).get("sha") != expected_head_sha:
        issues.append(f"PR detail head {detail.get('head', {}).get('sha')} does not match frozen head {expected_head_sha}")
    if sources.get("file_page_truncated_after_5000"):
        issues.append("PR files pagination reached the conservative 5000-file scan cap")
    if api_count != entries:
        issues.append(f"GitHub PR changed_files={api_count} but paginated entries={entries}")
    if not git_diff.get("ok"):
        issues.append("frozen-revision git diff verification failed: " + git_diff.get("error", "unknown"))
    elif git_diff.get("entries") != entries:
        issues.append(f"frozen-revision git diff entries={git_diff.get('entries')} but paginated entries={entries}")
    if issues:
        out["status"] = "incomplete" if git_diff.get("ok") or api_count != entries else "unverified"
        out["issues"] = issues
    else:
        out["status"] = "verified"
    if git_diff.get("merge_base"):
        out["git_merge_base"] = git_diff["merge_base"]
    return out


def iso_now():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def merged_before(detail, cutoff):
    merged = detail.get("merged_at")
    return merged and merged <= cutoff


def select_window(window):
    scanned = []
    page_urls = []
    for page in range(1, 5):
        url = f"repos/{window['repository']}/pulls?state=closed&sort=updated&direction=desc&per_page=100&page={page}"
        page_urls.append("https://api.github.com/" + url)
        batch = gh_api(url)
        if not batch:
            break
        scanned.extend(batch)
        if len(batch) < 100:
            break
    merged = [x for x in scanned if x.get("merged_at") and not x.get("draft") and merged_before(x, window["merge_cutoff_utc"])]
    merged.sort(key=lambda x: (x["merged_at"], x["number"]), reverse=True)
    selected = merged[: window["sample_count"]]
    next_excluded = merged[window["sample_count"]] if len(merged) > window["sample_count"] else None
    return selected, {
        "selection_scan_pages": page_urls,
        "scanned_closed_prs": len(scanned),
        "eligible_merged_prs_in_scan": len(merged),
        "selected_prs": [x["number"] for x in selected],
        "selected_merge_range": [selected[-1]["merged_at"], selected[0]["merged_at"]] if selected else None,
        "next_excluded_pr": {"number": next_excluded["number"], "merged_at": next_excluded["merged_at"]} if next_excluded else None,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="update sample-manifest.json")
    args = parser.parse_args()

    plan = json.loads((ROOT / "real-history-window-plan.json").read_text())
    manifest_path = ROOT / "sample-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    cutoff = plan["merge_cutoff_utc"]
    collected_at = iso_now()
    negative_sample_ids = {c.get("sample") for c in manifest.get("negative_controls", []) if c.get("sample")}

    projects = {p["id"]: p for p in manifest["projects"]}
    rust_window = next(w for w in plan["windows"] if w["language"] == "rust")
    ts_window = next(w for w in plan["windows"] if w["language"] == "typescript")
    overlay = rust_window["protected_fixture_overlay"]
    if "rust-serde-json-value-number" not in projects:
        rust_demo = projects["rust-demo-ledger"]
        projects["rust-serde-json-value-number"] = {
            "id": "rust-serde-json-value-number",
            "language": "rust",
            "repository": rust_window["repository"],
            "fixture": "counterfactual protected serde_json Value/Number fixture overlay",
            "fixture_provenance": {
                "kind": "upstream versioned release tree; no files copied into owned fixture",
                "fixture_ref": overlay["fixture_ref"],
                "fixture_commit": overlay["fixture_commit"],
                "source_paths": [p for unit in overlay["target_units"] for p in unit["paths"]],
            },
            "protected_overlay": {
                "overlay_version": overlay["overlay_version"],
                "predeclared_in": "real-history-window-plan.json",
                "rationale": overlay["rationale_predeclared"],
            },
            "verification_root": overlay["verification_root"],
            "guarantee_count": sum(unit["guarantees"] for unit in overlay["target_units"]),
            "target_units": [
                {"id": unit["id"], "function": unit["id"], "guarantees": unit["guarantees"], "paths": unit["paths"]}
                for unit in overlay["target_units"]
            ],
            "guarantee_dependency_prefixes": overlay["guarantee_dependency_prefixes"],
            "verification_input_prefixes": overlay["verification_input_prefixes"],
            "environment_exact_paths": rust_demo["environment_exact_paths"],
            "environment_suffixes": rust_demo["environment_suffixes"],
            "evidence_limitations": [
                "counterfactual adoption: upstream has no protected proofci policy or proof modules",
                "overlay is broad because exact transitive Rust call/type/feature/macro dependency evidence is unavailable",
                "no signed per-guarantee verification records exist for these upstream rows",
            ],
        }
        manifest["projects"].append(projects["rust-serde-json-value-number"])

    remeda = projects["ts-remeda-purry"]
    remeda["protected_overlay"] = {
        "overlay_version": ts_window["protected_fixture_overlay"]["overlay_version"],
        "predeclared_in": "real-history-window-plan.json",
        "rationale": ts_window["protected_fixture_overlay"]["rationale_predeclared"],
    }

    with tempfile.TemporaryDirectory(prefix="proofci-retrospective-upstreams-") as temp:
        verifier = RepoVerifier(temp)

        # Reverify and replenish existing frozen samples, especially previous_filename
        # fields that the first collection dropped for renames.
        existing_samples = []
        for sample in manifest["samples"]:
            repo = sample.get("repository") or projects[sample["project"]]["repository"]
            detail, files, sources = fetch_pr(repo, sample["pr"])
            git_diff = verifier.diff_count(repo, sample["pr"], sample["base_sha"], sample["head_sha"])
            sample["changed_files"] = files
            sample["changed_file_completeness"] = completeness(detail, files, git_diff, sources, sample["base_sha"], sample["head_sha"])
            sample["exact_observable_inputs_match"] = False
            if sample["id"] in negative_sample_ids and sample["project"] != "rust-demo-ledger":
                sample["cohort"] = "upstream_negative_control"
            elif sample["project"] == "rust-demo-ledger":
                sample["cohort"] = "owned_rust_control"
            else:
                sample["cohort"] = "purposive_typescript_edge_enriched"
            sample["sample_kind"] = "control" if sample["id"] in negative_sample_ids else "evaluation"
            existing_samples.append(sample)

        window_samples = []
        window_metadata = []
        project_by_window = {
            rust_window["id"]: "rust-serde-json-value-number",
            ts_window["id"]: "ts-remeda-purry",
        }
        for window in plan["windows"]:
            window = dict(window)
            window["merge_cutoff_utc"] = cutoff
            selected, selection_meta = select_window(window)
            selection_meta.update(verify_consecutive_with_search(window["repository"], selected, cutoff))
            rows = []
            for item in selected:
                pr = item["number"]
                detail, files, sources = fetch_pr(window["repository"], pr)
                base_sha = detail["base"]["sha"]
                head_sha = detail["head"]["sha"]
                git_diff = verifier.diff_count(window["repository"], pr, base_sha, head_sha)
                sample = {
                    "id": f"real-history-{project_by_window[window['id']]}-pr-{pr}",
                    "project": project_by_window[window["id"]],
                    "repository": window["repository"],
                    "pr": pr,
                    "title": detail["title"],
                    "author": detail.get("user", {}).get("login", "unknown"),
                    "state": detail["state"],
                    "draft": bool(detail.get("draft")),
                    "merged_at": detail["merged_at"],
                    "base_sha": base_sha,
                    "head_sha": head_sha,
                    "merge_commit_sha": detail.get("merge_commit_sha"),
                    "edit_class": "unclassified-consecutive-real-history",
                    "control_role": "none; predeclared consecutive evaluation row",
                    "selection": f"{window['id']}: predeclared consecutive merged-PR window; no hit-based exclusion",
                    "cohort": "real_history_consecutive_window",
                    "sample_kind": "evaluation",
                    "window_id": window["id"],
                    "exact_observable_inputs_match": False,
                    "changed_files": files,
                    "changed_file_completeness": completeness(detail, files, git_diff, sources, base_sha, head_sha),
                }
                rows.append({"pr": pr, "merged_at": detail["merged_at"], "base_sha": base_sha, "head_sha": head_sha})
                window_samples.append(sample)
            window_metadata.append({
                "id": window["id"],
                "language": window["language"],
                "repository": window["repository"],
                "predeclared_plan_file": "real-history-window-plan.json",
                "merge_cutoff_utc": cutoff,
                "collected_at_utc": collected_at,
                "selection_rule": plan["selection_rule"],
                **selection_meta,
                "rows": rows,
            })

    # Replace any older rows for these windows, then append in merge order.
    window_ids = {s["id"] for s in window_samples}
    manifest["samples"] = [s for s in existing_samples if s["id"] not in window_ids] + window_samples
    manifest["real_history_windows"] = window_metadata
    manifest["real_history_window_plan_file"] = "real-history-window-plan.json"
    manifest["original_frozen_at_utc"] = manifest.get("original_frozen_at_utc") or manifest.get("frozen_at_utc")
    manifest["frozen_at_utc"] = collected_at
    manifest["schema_version"] = 2

    text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    if args.write:
        manifest_path.write_text(text)
    print(json.dumps({
        "samples": len(manifest["samples"]),
        "new_window_samples": len(window_samples),
        "windows": [{k: w[k] for k in ("id", "selected_prs", "selected_merge_range")} for w in window_metadata],
        "completeness": dict(Counter(s["changed_file_completeness"]["status"] for s in manifest["samples"])),
        "write": args.write,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
