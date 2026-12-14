#!/usr/bin/env python3
"""Regression tests for the offline retrospective analyzer."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("retrospective_analyze", ROOT / "analyze.py")
analyze = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = analyze
spec.loader.exec_module(analyze)


def synthetic_project():
    return {
        "id": "synthetic",
        "repository": "example/synthetic",
        "language": "rust",
        "environment_exact_paths": ["Cargo.toml"],
        "environment_suffixes": [],
        "guarantee_dependency_prefixes": ["src/"],
        "verification_input_prefixes": ["src/"],
        "target_units": [
            {"id": "target", "function": "target::run", "guarantees": 1, "paths": ["src/target.rs"]}
        ],
    }


def synthetic_rules():
    return {
        "policy_prefixes": ["proofci.yaml", "proofci/Contract.lean", "proofci/Contract/"],
        "proof_prefixes": ["proofci/Proofs.lean", "proofci/Proofs/", "proofci/mutants/"],
    }


def synthetic_sample(changed_files, completeness=None):
    return {
        "id": "synthetic-pr",
        "project": "synthetic",
        "repository": "example/synthetic",
        "pr": 1,
        "title": "synthetic",
        "base_sha": "0" * 40,
        "head_sha": "1" * 40,
        "edit_class": "test",
        "control_role": "test",
        "selection": "test",
        "exact_observable_inputs_match": False,
        "changed_file_completeness": completeness or {
            "status": "verified",
            "api_changed_files": len(changed_files),
            "manifest_entries": len(changed_files),
            "git_diff_entries": len(changed_files),
            "verified_at_revisions": True,
        },
        "changed_files": changed_files,
    }


def file_entry(filename, status="modified", previous=None):
    entry = {"filename": filename, "status": status, "additions": 1, "deletions": 1, "changes": 2, "sha": "abc"}
    if previous is not None:
        entry["previous_filename"] = previous
    return entry


class ClassificationRegressionTest(unittest.TestCase):
    def classify(self, sample):
        return analyze.classify_sample(sample, synthetic_project(), synthetic_rules())

    def test_rename_out_of_protected_path_counts_old_path(self):
        row = self.classify(synthetic_sample([
            file_entry("docs/proof-notes.md", "renamed", "proofci/Proofs.lean")
        ]))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertIn("proofci/Proofs.lean", row["proof_hits"])

    def test_rename_into_protected_path_counts_new_path(self):
        row = self.classify(synthetic_sample([
            file_entry("proofci/Proofs.lean", "renamed", "docs/proof-notes.md")
        ]))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertIn("proofci/Proofs.lean", row["proof_hits"])

    def test_deleted_protected_path_is_not_a_prospective_overlap(self):
        row = self.classify(synthetic_sample([
            file_entry("proofci/Proofs.lean", "removed")
        ]))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertIn("proofci/Proofs.lean", row["proof_hits"])

    def test_incomplete_changed_file_list_is_conservative_unknown(self):
        completeness = {
            "status": "incomplete",
            "api_changed_files": 101,
            "manifest_entries": 100,
            "git_diff_entries": 101,
            "verified_at_revisions": True,
            "reason": "test truncation",
        }
        row = self.classify(synthetic_sample([file_entry("docs/readme.md")], completeness))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertFalse(row["input_integrity"]["complete"])

    def test_overlay_only_whole_input_result_is_prospective_not_a_hit(self):
        row = self.classify(synthetic_sample([file_entry("docs/readme.md")]))
        self.assertEqual(row["classification"], "prospective_whole_input_overlap")
        self.assertNotIn("hit", row["classification"])

    def test_unknown_file_status_is_conservative_unknown(self):
        row = self.classify(synthetic_sample([file_entry("docs/readme.md", "mystery")]))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertFalse(row["input_integrity"]["complete"])

    def test_rename_without_previous_path_is_conservative_unknown(self):
        row = self.classify(synthetic_sample([file_entry("docs/proof-notes.md", "renamed")]))
        self.assertEqual(row["classification"], "unknown_requires_full_verification")
        self.assertFalse(row["input_integrity"]["complete"])



class PureCheckRegressionTest(unittest.TestCase):
    def copy_experiment(self, destination):
        shutil.copytree(
            ROOT,
            destination,
            ignore=shutil.ignore_patterns("__pycache__", ".pytest_cache"),
        )

    def test_repeated_tamper_checks_stay_nonzero_and_do_not_rewrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "experiment"
            self.copy_experiment(copy)
            results = copy / "results.json"
            original = results.read_bytes()
            results.write_bytes(original + b"\n# tampered\n")
            tampered = results.read_bytes()

            first = subprocess.run(
                [sys.executable, "analyze.py", "--check"],
                cwd=copy,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            after_first = results.read_bytes()
            second = subprocess.run(
                [sys.executable, "analyze.py", "--check"],
                cwd=copy,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            after_second = results.read_bytes()

            self.assertNotEqual(first.returncode, 0, first.stderr + first.stdout)
            self.assertNotEqual(second.returncode, 0, second.stderr + second.stdout)
            self.assertEqual(after_first, tampered, "--check rewrote results.json on the first failure")
            self.assertEqual(after_second, tampered, "--check rewrote results.json on the second failure")


if __name__ == "__main__":
    unittest.main()
