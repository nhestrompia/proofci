"""Policy-change approval rules in action/run.py (GitHub API mocked)."""

import io
import json
import os
import shutil
import subprocess
import sys
import unittest
import tempfile
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "action"))

import run  # noqa: E402
import select_language  # noqa: E402
import approve as approve_action  # noqa: E402
import comment as comment_action  # noqa: E402
import runner_guard  # noqa: E402
from proofci.summary import comment_marker  # noqa: E402
from proofci import summary  # noqa: E402

HEAD = "a" * 40
ACTION_COMMIT = "c" * 40
CANDIDATE_DIGEST = "sha256:" + "a" * 64
FULL_DIGEST = "sha256:" + "b" * 64
TOOLCHAIN_REPO = "ghcr.io/acme/proofci-toolchain"
CANDIDATE_REF = f"{TOOLCHAIN_REPO}@{CANDIDATE_DIGEST}"
FULL_REF = f"{TOOLCHAIN_REPO}@{FULL_DIGEST}"
OVERRIDE_REF = "ghcr.io/acme/proofci-toolchain@sha256:" + "c" * 64

FAKE_DOCKER = r'''#!/usr/bin/env python3
import json
import os
import sys
import time

config = json.loads(open(os.environ["FIXTURE_CONFIG"]).read())
state_path = os.environ["FIXTURE_STATE"]


def event(name, **fields):
    record = {"event": name, **fields}
    with open(os.environ["FIXTURE_EVENTS"], "a") as handle:
        handle.write(json.dumps(record) + "\n")


def load_state():
    try:
        with open(state_path) as handle:
            return json.load(handle)
    except FileNotFoundError:
        return {"pulled": list(config.get("cached", []))}


def save_state(state):
    with open(state_path, "w") as handle:
        json.dump(state, handle)


args = sys.argv[1:]
if args[:3] == ["buildx", "imagetools", "inspect"]:
    ref = args[3]
    tag = ref.rsplit(":", 1)[1]
    event("manifest-inspect", ref=ref)
    digest = config.get("digests", {}).get(tag)
    if digest is None:
        sys.exit(2)
    print(json.dumps({"digest": digest}))
elif args[:2] == ["image", "inspect"]:
    ref = args[2]
    event("image-inspect", ref=ref)
    sys.exit(0 if ref in load_state()["pulled"] else 1)
elif args[:2] == ["image", "rm"]:
    ref = args[2]
    event("image-rm", ref=ref)
    state = load_state()
    state["pulled"] = [pulled for pulled in state["pulled"] if pulled != ref]
    save_state(state)
elif args[:2] == ["pull", "-q"]:
    ref = args[2]
    event("pull", ref=ref)
    if config.get("pull_delay"):
        time.sleep(float(config["pull_delay"]))
    if ref in config.get("fail_pulls", []):
        print("simulated pull failure", file=sys.stderr)
        sys.exit(7)
    state = load_state()
    if ref not in state["pulled"]:
        state["pulled"].append(ref)
    save_state(state)
    print(ref)
else:
    print("unsupported docker arguments: " + repr(args), file=sys.stderr)
    sys.exit(2)
'''

FAKE_GH = r'''#!/usr/bin/env python3
import json
import os
import sys
import time

config = json.loads(open(os.environ["FIXTURE_CONFIG"]).read())


def event(name, **fields):
    record = {"event": name, **fields}
    with open(os.environ["FIXTURE_EVENTS"], "a") as handle:
        handle.write(json.dumps(record) + "\n")


args = sys.argv[1:]
production_suffix = [
    "--repo", os.environ["ACTION_REPOSITORY"],
    "--signer-workflow", os.environ["ACTION_REPOSITORY"] + "/.github/workflows/ci.yml",
    "--source-ref", "refs/heads/main",
    "--source-digest", os.environ["ACTION_REF"],
    "--signer-digest", os.environ["ACTION_REF"],
    "--deny-self-hosted-runners",
]
experiment_suffix = [
    "--repo", "nhestrompia/proofci",
    "--signer-workflow", "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
    "--source-ref", "refs/heads/t3/squashfs-trust-policy-1",
    "--source-digest", "b" * 40,
    "--signer-digest", "b" * 40,
    "--deny-self-hosted-runners",
]
if args[:2] != ["attestation", "verify"] or len(args) < 3 or args[3:] not in (production_suffix, experiment_suffix):
    print("unsupported gh arguments: " + repr(args), file=sys.stderr)
    sys.exit(2)
ref = args[2]
digest = ref.rsplit("@", 1)[1]
event("verify-start", ref=ref, digest=digest)
if config.get("verify_delay"):
    time.sleep(float(config["verify_delay"]))
verified = bool(config.get("verify", {}).get(digest, False))
event("verify-end", ref=ref, digest=digest, verified=verified)
sys.exit(0 if verified else 1)
'''


def review(login, state="APPROVED", commit=HEAD, association="COLLABORATOR"):
    return {"user": {"login": login}, "state": state, "commit_id": commit, "author_association": association}


class FakeResponse(io.BytesIO):
    def __init__(self, items, next_url=None):
        super().__init__(json.dumps(items).encode())
        self.headers = {"Link": f'<{next_url}>; rel="next"'} if next_url else {}

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return False


class RunnerGuardTests(unittest.TestCase):
    def test_github_hosted_runs(self):
        self.assertIsNone(runner_guard.refusal({"RUNNER_ENVIRONMENT": "github-hosted"}))

    def test_self_hosted_is_refused_without_opt_in(self):
        for env in ({"RUNNER_ENVIRONMENT": "self-hosted"}, {}, {"RUNNER_ENVIRONMENT": "self-hosted", "ALLOW_SELF_HOSTED": "false"},
                    {"RUNNER_ENVIRONMENT": "self-hosted", "ALLOW_SELF_HOSTED": "yes"}):
            reason = runner_guard.refusal(env)
            self.assertIsNotNone(reason, env)
            self.assertIn("allow-self-hosted: true", reason)
        self.assertIn("this runner is self-hosted", runner_guard.refusal({"RUNNER_ENVIRONMENT": "self-hosted"}))
        self.assertIn("RUNNER_ENVIRONMENT is not set", runner_guard.refusal({}))

    def test_explicit_opt_in_runs_with_a_warning(self):
        env = {"RUNNER_ENVIRONMENT": "self-hosted", "ALLOW_SELF_HOSTED": "true"}
        self.assertIsNone(runner_guard.refusal(env))
        with mock.patch.dict(os.environ, env, clear=True), mock.patch("builtins.print") as printed:
            self.assertEqual(runner_guard.main(), 0)
        self.assertIn("::warning::", printed.call_args.args[0])

    def test_refusal_fails_the_step(self):
        with mock.patch.dict(os.environ, {"RUNNER_ENVIRONMENT": "self-hosted"}, clear=True), \
                mock.patch("builtins.print") as printed:
            self.assertEqual(runner_guard.main(), 1)
        self.assertTrue(printed.call_args.args[0].startswith("::error::ProofCI runs only on GitHub-hosted runners"))

    def test_guard_is_the_first_step_and_defaults_closed(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        self.assertEqual(action["inputs"]["allow-self-hosted"]["default"], "false")
        steps = action["runs"]["steps"]
        self.assertIn("action/runner_guard.py", steps[0]["run"])
        self.assertEqual(steps[0]["env"], {"ALLOW_SELF_HOSTED": "${{ inputs.allow-self-hosted }}"})
        self.assertNotIn("continue-on-error", steps[0])
        self.assertNotIn("if", steps[0])
        relax = next(i for i, step in enumerate(steps) if "apparmor_restrict_unprivileged_userns" in step.get("run", ""))
        self.assertGreater(relax, 0)

    def test_refused_runner_reads_and_publishes_nothing(self):
        # A reused runner may hold a previous run's .proofci/out: no step that would
        # approve from it, rerun the check, post it or upload it may run after a refusal.
        import yaml
        steps = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())["runs"]["steps"]
        self.assertEqual(steps[0]["id"], "runner")
        for step in steps[1:]:
            condition = str(step.get("if", ""))
            if "always()" in condition and step.get("name") != "Set ProofCI result":
                self.assertIn("steps.runner.outcome == 'success'", condition, step["name"])


class LanguageSelectionTests(unittest.TestCase):
    def require_yaml(self):
        if select_language._load_yaml() is None:
            self.skipTest("PyYAML is not installed")

    def language(self, text=None):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "proofci.yaml"
            if text is not None:
                path.write_text(text)
            return select_language.manifest_language(path)

    def test_simple_scalars_and_the_manifest_default(self):
        self.require_yaml()
        self.assertEqual(self.language("version: 1\n"), "rust")
        self.assertEqual(self.language("language: rust\n"), "rust")
        self.assertEqual(self.language("language: typescript\n"), "typescript")
        self.assertEqual(self.language("language: typescript # project kind\n"), "typescript")
        self.assertEqual(self.language('language: "typescript"\n'), "typescript")
        self.assertEqual(self.language("language: 'typescript'\n"), "typescript")
        self.assertEqual(self.language('"language": typescript\n'), "typescript")

    def test_flow_and_block_mappings_have_the_same_language(self):
        self.require_yaml()
        for language in ("rust", "typescript"):
            with self.subTest(language=language):
                block = f"version: 1\nlanguage: {language}\n"
                flow = "{version: 1, language: " + language + "}\n"
                self.assertEqual(self.language(block), language)
                self.assertEqual(self.language(flow), language)
        self.assertEqual(self.language('{version: 1, "language": "typescript"}\n'), "typescript")

    def test_parseable_mapping_without_a_top_level_language_keeps_the_rust_default(self):
        self.require_yaml()
        self.assertEqual(self.language("policy:\n  language: typescript\n"), "rust")
        self.assertEqual(self.language("targets: []\n"), "rust")

    def test_ambiguous_or_inapplicable_manifests_select_the_full_image(self):
        self.require_yaml()
        for text in (
            None,
            "",
            "not yaml: [unclosed\n",
            "---\nlanguage: typescript\n---\nlanguage: rust\n",
            "language: python\n",
            "language: [typescript]\n",
            "language:\n",
            "language: typescript\nlanguage: rust\n",
            "{language: typescript, language: typescript}\n",
            "targets:\n  - id: one\n    id: two\n",
            "defaults: &defaults\n  version: 1\n<<: *defaults\nlanguage: typescript\n",
            "language: &language typescript\n",
            "default: &default typescript\nlanguage: *default\n",
            "language: |-\n  typescript\n",
            "language: typescript\ncustom: !proofci value\n",
        ):
            self.assertIsNone(self.language(text), text)

    def test_yaml_node_depth_and_count_bounds_select_the_full_image(self):
        self.require_yaml()
        deep = "nested: " + "[" * (select_language.MAX_YAML_DEPTH + 1) + "1" + "]" * (select_language.MAX_YAML_DEPTH + 1) + "\n"
        self.assertIsNone(self.language(deep))
        many = "items: [" + ", ".join("value" for _ in range(select_language.MAX_YAML_NODES + 1)) + "]\n"
        self.assertIsNone(self.language(many))

    def test_invalid_utf8_and_empty_files_select_the_full_image(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "proofci.yaml"
            path.write_bytes(b"language: typescript\n\xff")
            self.assertIsNone(select_language.manifest_language(path))
            path.write_bytes(b"")
            self.assertIsNone(select_language.manifest_language(path))

    def test_leaf_symlinks_and_oversized_manifests_are_not_read(self):
        self.require_yaml()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "target.yaml"
            target.write_text("language: typescript\n")
            link = root / "proofci.yaml"
            link.symlink_to(target)
            self.assertIsNone(select_language.manifest_language(link))
            link.unlink()
            link.write_text("version: 1\n" + " " * select_language.MAX_MANIFEST_BYTES)
            self.assertIsNone(select_language.manifest_language(link))

    def test_manifest_paths_reject_escapes_and_symlinked_directories(self):
        self.require_yaml()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "checkout"
            real = root / "real"
            real.mkdir(parents=True)
            (real / "proofci.yaml").write_text("language: typescript\n")
            (root / "link").symlink_to(real, target_is_directory=True)
            self.assertIsNone(select_language.language_at(root, "link"))
            self.assertIsNone(select_language.language_at(root, "../outside"))
            self.assertIsNone(select_language.language_at(root, "/absolute"))
            self.assertEqual(select_language.language_at(root, "real"), "typescript")

    def test_yaml_import_cannot_come_from_the_invocation_workspace(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            workspace = root / "workspace"
            trusted = root / "trusted"
            workspace.mkdir()
            trusted.mkdir()
            (workspace / "yaml.py").write_text("raise RuntimeError('untrusted yaml imported')\n")
            (trusted / "yaml.py").write_text("TRUSTED = True\n")
            action = Path(select_language.__file__).resolve().parent
            script = (
                "import sys; sys.path.insert(0, " + repr(str(action)) + "); "
                "import select_language; "
                "module = select_language._load_yaml(); "
                "print(module.__file__ if module else 'missing')"
            )
            env = os.environ.copy()
            pythonpath = [str(trusted)]
            if env.get("PYTHONPATH"):
                pythonpath.append(env["PYTHONPATH"])
            env["PYTHONPATH"] = os.pathsep.join(pythonpath)
            result = subprocess.run(
                [sys.executable, "-c", script], cwd=workspace, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=10,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), str(trusted / "yaml.py"))

    def test_missing_yaml_parser_selects_the_full_image(self):
        with mock.patch.object(select_language, "_load_yaml", return_value=None):
            self.assertIsNone(self.language("language: typescript\n"))

    def test_repository_examples_keep_their_supported_language(self):
        self.require_yaml()
        root = Path(__file__).resolve().parents[1]
        manifests = sorted(root.glob("examples/*/proofci.yaml"))
        self.assertGreater(len(manifests), 10)
        for manifest in manifests:
            expected = "typescript" if manifest.parent.name.startswith("ts-") else "rust"
            self.assertEqual(select_language.manifest_language(manifest), expected, manifest)

    def test_only_the_same_supported_language_in_base_and_head_is_selected(self):
        self.require_yaml()
        cases = (
            ("rust", "rust", "rust"),
            ("typescript", "typescript", "typescript"),
            ("rust", "typescript", "full"),
            ("typescript", None, "full"),
            (None, "rust", "full"),
            (None, None, "full"),
        )
        for base_language, head_language, expected in cases:
            with self.subTest(base=base_language, head=head_language), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                for policy, language in (("base", base_language), ("head", head_language)):
                    directory = root / ".proofci" / policy / "pkg"
                    directory.mkdir(parents=True)
                    if language is not None:
                        (directory / "proofci.yaml").write_text(f"language: {language}\n")
                output = root / "output"
                old = Path.cwd()
                os.chdir(root)
                try:
                    with mock.patch.dict(os.environ, {"PROOFCI_PATH": "pkg", "GITHUB_OUTPUT": str(output)}, clear=True):
                        self.assertEqual(select_language.main(), 0)
                finally:
                    os.chdir(old)
                self.assertIn(f"variant={expected}\n", output.read_text())

    def test_selection_outputs_full_when_the_yaml_parser_is_missing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for policy in ("base", "head"):
                directory = root / ".proofci" / policy / "pkg"
                directory.mkdir(parents=True)
                (directory / "proofci.yaml").write_text("language: typescript\n")
            output = root / "output"
            old = Path.cwd()
            os.chdir(root)
            try:
                with mock.patch.dict(os.environ, {"PROOFCI_PATH": "pkg", "GITHUB_OUTPUT": str(output)}, clear=True):
                    with mock.patch.object(select_language, "_load_yaml", return_value=None):
                        self.assertEqual(select_language.main(), 0)
            finally:
                os.chdir(old)
            self.assertIn("variant=full\n", output.read_text())

    def test_language_selection_happens_after_checkout_and_before_image_resolution(self):
        self.require_yaml()
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        steps = action["runs"]["steps"]
        positions = {step.get("id"): index for index, step in enumerate(steps)}
        self.assertLess(positions["refs"], positions["language"])
        self.assertLess(positions["language"], positions["image"])
        self.assertEqual(steps[positions["language"]]["env"]["PROOFCI_PATH"], "${{ inputs.path }}")
        image = steps[positions["image"]]
        self.assertEqual(image["env"]["IMAGE_VARIANT"], "${{ steps.language.outputs.variant }}")
        self.assertIn('tag="$commit-$variant"', image["run"])
        self.assertIn('using the full image', image["run"])
        self.assertIn('digest_for "$commit"', image["run"])
        self.assertIn('--signer-workflow "$ACTION_REPOSITORY/.github/workflows/ci.yml"', image["run"])
        self.assertIn('--source-ref refs/heads/main --source-digest "$commit"', image["run"])
        self.assertIn('echo "variant=$variant" >> "$GITHUB_OUTPUT"', image["run"])


    def test_signed_pull_follows_verified_provenance(self):
        self.require_yaml()
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        step = next(step for step in action["runs"]["steps"] if step.get("id") == "image")
        script = step["run"]
        self.assertNotIn('start_pull', script)
        self.assertNotIn('cancel_pull', script)
        self.assertNotIn('finish_pull', script)
        self.assertNotIn('docker image rm', script)
        self.assertLess(script.index('verifies "$candidate"'), script.index('elif docker pull -q "$execution_ref"'))
        self.assertNotIn('docker run', script)


class ImageShellTests(unittest.TestCase):
    def image_script(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        return next(step for step in action["runs"]["steps"] if step.get("id") == "image")["run"]

    def run_image_step(self, config, overrides=None):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bin_dir = root / "bin"
            bin_dir.mkdir()
            for name, source in (("docker", FAKE_DOCKER), ("gh", FAKE_GH)):
                executable = bin_dir / name
                executable.write_text(source)
                executable.chmod(0o755)
            config_path = root / "config.json"
            events_path = root / "events.jsonl"
            state_path = root / "state.json"
            output_path = root / "github-output"
            script_path = root / "image.sh"
            config_path.write_text(json.dumps(config))
            events_path.touch()
            state_path.write_text(json.dumps({"pulled": list(config.get("cached", []))}))
            script_path.write_text(self.image_script())
            env = {
                "PATH": str(bin_dir) + os.pathsep + os.environ.get("PATH", ""),
                "FIXTURE_CONFIG": str(config_path),
                "FIXTURE_EVENTS": str(events_path),
                "FIXTURE_STATE": str(state_path),
                "IMAGE": "",
                "RUNNER_IMAGE": "",
                "OPT_HOST_MOUNT": "",
                "VERIFIED_SOURCE_COMMIT": "",
                "VERIFIED_SOURCE_IMAGE": "",
                "VERIFIED_SOURCE_RECEIPT": "",
                "RUNNER_HOST_MOUNT": "",
                "ACTION_REF": ACTION_COMMIT,
                "ACTION_REPOSITORY": "Acme/ProofCI",
                "IMAGE_VARIANT": "full",
                "GH_TOKEN": "token",
                "GITHUB_OUTPUT": str(output_path),
            }
            env.update(overrides or {})
            result = subprocess.run(
                ["bash", str(script_path)], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, timeout=10)
            events = [json.loads(line) for line in events_path.read_text().splitlines()]
            output = output_path.read_text() if output_path.exists() else ""
            return result, events, output

    def config(self, digests=None, verify=None, **extra):
        return {
            "digests": digests if digests is not None else {ACTION_COMMIT: FULL_DIGEST},
            "verify": verify if verify is not None else {FULL_DIGEST: True},
            **extra,
        }

    def test_signed_success_verifies_before_pulling(self):
        result, events, output = self.run_image_step(self.config())
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertLess(kinds.index("verify-end"), kinds.index("pull"))
        self.assertNotIn("image-rm", kinds)
        self.assertEqual([event["ref"] for event in events if event["event"] == "pull"], [FULL_REF])
        self.assertRegex(result.stdout, r"proofci-action verify_seconds=\d+ outcome=success")
        self.assertRegex(result.stdout, r"proofci-action pull_seconds=\d+ outcome=success")
        self.assertIn(f"image={FULL_REF}\n", output)
        self.assertIn("provenance=verified\n", output)
        self.assertIn("variant=full\n", output)

    def test_candidate_fallback_pulls_only_the_verified_full_image(self):
        config = self.config(
            digests={f"{ACTION_COMMIT}-rust": CANDIDATE_DIGEST, ACTION_COMMIT: FULL_DIGEST},
            verify={CANDIDATE_DIGEST: False, FULL_DIGEST: True},
        )
        result, events, output = self.run_image_step(config, {"IMAGE_VARIANT": "rust"})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        pulled = [event["ref"] for event in events if event["event"] == "pull"]
        inspected = [event["ref"] for event in events if event["event"] == "image-inspect"]
        self.assertEqual(pulled, [FULL_REF])
        self.assertEqual(inspected, [FULL_REF])
        self.assertNotIn(CANDIDATE_REF, pulled)
        self.assertNotIn("image-rm", [event["event"] for event in events])
        self.assertIn("outcome=failure", result.stdout)
        self.assertIn("outcome=success", result.stdout)
        self.assertIn("using the full image", result.stdout)
        self.assertIn("variant=full\n", output)

    def test_failed_full_verification_never_inspects_or_pulls_the_image(self):
        result, events, output = self.run_image_step(self.config(verify={FULL_DIGEST: False}))
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertNotIn("image-inspect", kinds)
        self.assertNotIn("pull", kinds)
        self.assertRegex(result.stdout, r"proofci-action verify_seconds=\d+ outcome=failure")
        self.assertIn("has no valid provenance", result.stdout)
        self.assertEqual(output, "")

    def test_pull_failure_reports_its_elapsed_phase_timing(self):
        result, events, _ = self.run_image_step(self.config(fail_pulls=[FULL_REF]))
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("pull", [event["event"] for event in events])
        self.assertRegex(result.stdout, r"proofci-action pull_seconds=\d+ outcome=failure")
        self.assertIn("::error::The toolchain image could not be pulled.", result.stdout)

    def test_override_image_is_pulled_without_provenance_verification(self):
        result, events, output = self.run_image_step(self.config(), {"IMAGE": OVERRIDE_REF})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertNotIn("manifest-inspect", kinds)
        self.assertNotIn("verify-start", kinds)
        self.assertEqual([event["ref"] for event in events if event["event"] == "pull"], [OVERRIDE_REF])
        self.assertIn("provenance is not checked", result.stdout)
        self.assertIn("provenance=override\n", output)
        self.assertIn("variant=override\n", output)

    def test_invalid_override_image_is_rejected_before_any_docker_use(self):
        result, events, output = self.run_image_step(self.config(), {"IMAGE": "not a safe reference"})
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(events, [])
        self.assertIn("not a safe image reference", result.stdout)
        self.assertEqual(output, "")

    def experimental_overrides(self, receipt):
        experiment_repo = "ghcr.io/nhestrompia/proofci-toolchain"
        return {
            "GITHUB_ACTION_PATH": str(Path(__file__).resolve().parents[1]),
            "ACTION_REPOSITORY": "nhestrompia/proofci",
            "IMAGE_VARIANT": "rust",
            "RUNNER_IMAGE": experiment_repo + "@sha256:" + "d" * 64,
            "OPT_HOST_MOUNT": "/tmp/proofci-opt",
            "RUNNER_HOST_MOUNT": "/tmp/proofci-runner",
            "VERIFIED_SOURCE_COMMIT": ACTION_COMMIT,
            "VERIFIED_SOURCE_IMAGE": experiment_repo + "@sha256:" + "e" * 64,
            "VERIFIED_SOURCE_RECEIPT": str(receipt),
        }

    def write_receipt(self, root, **changes):
        receipt = {
            "schema": "proofci-squashfs-source-verification-v2",
            "source_commit": ACTION_COMMIT,
            "source_index": CANDIDATE_DIGEST,
            "source_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "e" * 64,
            "runner_image": "ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "d" * 64,
            "artifact_digest": "sha256:" + "f" * 64,
            "experiment_source_ref": "refs/heads/t3/squashfs-trust-policy-1",
            "experiment_signer_workflow": "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml",
            "experiment_source_digest": "b" * 40,
        }
        receipt.update(changes)
        path = root / "receipt.json"
        path.write_text(json.dumps(receipt))
        return path

    def test_experimental_inputs_without_runner_are_rejected_before_any_docker_use(self):
        result, events, output = self.run_image_step(self.config(), {"OPT_HOST_MOUNT": "/tmp/proofci-opt"})
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(events, [])
        self.assertIn("require a digest-pinned runner-image", result.stdout)
        self.assertEqual(output, "")

    def test_runner_image_rejects_the_unsigned_image_override_before_any_docker_use(self):
        result, events, output = self.run_image_step(self.config(), {
            "IMAGE": OVERRIDE_REF,
            "RUNNER_IMAGE": TOOLCHAIN_REPO + "@sha256:" + "d" * 64,
        })
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(events, [])
        self.assertIn("cannot be combined with the image override", result.stdout)
        self.assertEqual(output, "")

    def test_runner_image_requires_the_complete_authenticated_mount_contract(self):
        result, events, output = self.run_image_step(self.config(), {
            "RUNNER_IMAGE": TOOLCHAIN_REPO + "@sha256:" + "d" * 64,
        })
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(events, [])
        self.assertIn("requires opt-host-mount, runner-host-mount", result.stdout)
        self.assertEqual(output, "")

    def test_wrong_runner_receipt_is_rejected_before_runner_verification_or_pull(self):
        with tempfile.TemporaryDirectory() as tmp:
            receipt = self.write_receipt(Path(tmp), runner_image="ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "9" * 64)
            config = self.config(
                digests={f"{ACTION_COMMIT}-rust": CANDIDATE_DIGEST, ACTION_COMMIT: FULL_DIGEST},
                verify={CANDIDATE_DIGEST: True, FULL_DIGEST: True},
            )
            result, events, output = self.run_image_step(config, self.experimental_overrides(receipt))
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertIn("verify-start", kinds)
        self.assertNotIn("pull", kinds)
        self.assertEqual(len([event for event in events if event.get("digest") == "sha256:" + "d" * 64]), 0)
        self.assertIn("does not match the requested runner image", result.stderr + result.stdout)
        self.assertEqual(output, "")

    def test_verified_experimental_runner_pulls_only_the_attested_runner(self):
        with tempfile.TemporaryDirectory() as tmp:
            receipt = self.write_receipt(Path(tmp))
            config = self.config(
                digests={f"{ACTION_COMMIT}-rust": CANDIDATE_DIGEST, ACTION_COMMIT: FULL_DIGEST},
                verify={CANDIDATE_DIGEST: True, FULL_DIGEST: True, "sha256:" + "d" * 64: True, "sha256:" + "f" * 64: True},
            )
            result, events, output = self.run_image_step(config, self.experimental_overrides(receipt))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        pulled = [event["ref"] for event in events if event["event"] == "pull"]
        self.assertEqual(pulled, ["ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "d" * 64])
        self.assertIn("experimental-runner-verified-source\n", output)
        self.assertIn("image=ghcr.io/nhestrompia/proofci-toolchain@sha256:" + "d" * 64 + "\n", output)
        self.assertIn("digest=ghcr.io/nhestrompia/proofci-toolchain@" + CANDIDATE_DIGEST + "\n", output)

    def test_missing_runner_attestation_rejects_before_pull(self):
        with tempfile.TemporaryDirectory() as tmp:
            receipt = self.write_receipt(Path(tmp))
            config = self.config(
                digests={f"{ACTION_COMMIT}-rust": CANDIDATE_DIGEST, ACTION_COMMIT: FULL_DIGEST},
                verify={CANDIDATE_DIGEST: True, FULL_DIGEST: True, "sha256:" + "d" * 64: False, "sha256:" + "f" * 64: True},
            )
            result, events, output = self.run_image_step(config, self.experimental_overrides(receipt))
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertNotIn("pull", kinds)
        self.assertIn("has no valid provenance", result.stdout)
        self.assertEqual(output, "")

    def test_cached_verified_image_is_not_pulled_again(self):
        result, events, output = self.run_image_step(self.config(cached=[FULL_REF]))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertIn("image-inspect", kinds)
        self.assertNotIn("pull", kinds)
        self.assertRegex(result.stdout, r"proofci-action pull_seconds=\d+ outcome=cached")
        self.assertIn(f"image={FULL_REF}\n", output)

    def test_pull_cannot_overlap_a_slow_provenance_verification(self):
        result, events, _ = self.run_image_step(self.config(verify_delay=0.25))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        kinds = [event["event"] for event in events]
        self.assertLess(kinds.index("verify-end"), kinds.index("pull"))


class BridgeLimitTests(unittest.TestCase):
    def test_limits_reach_the_container_only_when_set(self):
        with mock.patch.dict(os.environ, {"PROOFCI_BRIDGE_TIMEOUT": "30", "PROOFCI_BRIDGE_BUDGET": ""}):
            self.assertEqual(run.bridge_limits(), ["-e", "PROOFCI_BRIDGE_TIMEOUT=30"])
        with mock.patch.dict(os.environ, {"PROOFCI_BRIDGE_TIMEOUT": "", "PROOFCI_BRIDGE_BUDGET": "60"}):
            self.assertEqual(run.bridge_limits(), ["-e", "PROOFCI_BRIDGE_BUDGET=60"])


class ActionPathTests(unittest.TestCase):
    def test_action_input_path_is_canonical_and_cannot_escape(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            self.assertEqual(run.repository_path("sub//pkg"), "sub/pkg")
            self.assertEqual(run.subdir(root, "sub/pkg"), (root / "sub/pkg").resolve())
            for hostile in ("../outside", "/tmp/outside", "sub/../../outside", "~/outside", "bad\\path"):
                with self.subTest(hostile=hostile), self.assertRaises(SystemExit):
                    run.subdir(root, hostile)

    def test_replay_environment_carries_only_trusted_structured_context(self):
        env = {"PROOFCI_PATH": "sub/pkg", "IMAGE_PROVENANCE": "override", "PROOFCI_APPROVER": "alice"}
        with mock.patch.dict(os.environ, env, clear=True):
            values = run.replay_env("head")
        self.assertIn("PROOFCI_REPLAY_PATH=sub/pkg", values)
        self.assertIn("PROOFCI_REPLAY_POLICY=head", values)
        self.assertIn("PROOFCI_REPLAY_IMAGE_PROVENANCE=override", values)
        self.assertIn("PROOFCI_POLICY_APPROVED=1", values)
        with mock.patch.dict(os.environ, {"PROOFCI_PATH": "../outside"}, clear=True), self.assertRaises(SystemExit):
            run.replay_env("base")


class ApprovalTests(unittest.TestCase):
    def approved(self, reviews, approvers=None, author="author"):
        env = {"PR_NUMBER": "7", "GH_TOKEN": "t", "API_URL": "https://api.github.test",
               "REPOSITORY": "o/r", "PR_AUTHOR": author}
        body = io.BytesIO(json.dumps(reviews).encode())
        with mock.patch.dict(os.environ, env), \
                mock.patch.object(run.urllib.request, "urlopen", return_value=mock.MagicMock(
                    __enter__=lambda s: body, __exit__=lambda *a: False)):
            return run.approved_on(HEAD, approvers)

    def test_default_any_collaborator_but_the_author(self):
        self.assertEqual(self.approved([review("carol")]), "carol")
        self.assertIsNone(self.approved([review("author")]))
        self.assertIsNone(self.approved([review("drive-by", association="CONTRIBUTOR")]))

    def test_approval_must_be_on_the_exact_commit(self):
        self.assertIsNone(self.approved([review("carol", commit="b" * 40)]))

    def test_latest_decision_wins(self):
        self.assertIsNone(self.approved([review("carol"), review("carol", state="CHANGES_REQUESTED")]))

    def test_designated_approvers(self):
        self.assertIsNone(self.approved([review("carol")], approvers=["alice"]))
        self.assertEqual(self.approved([review("Alice", association="NONE")], approvers=["alice"]), "Alice")
        self.assertIsNone(self.approved([review("alice")], approvers=["alice"], author="alice"))

    def test_reads_every_page(self):
        # 250 reviews: the approval on the head commit is on the third page,
        # and an earlier page has the same reviewer's outdated "changes requested".
        page1 = [review(f"r{i}", state="COMMENTED") for i in range(99)] + [review("carol", state="CHANGES_REQUESTED")]
        page2 = [review(f"s{i}", state="COMMENTED") for i in range(100)]
        page3 = [review(f"t{i}", state="COMMENTED") for i in range(49)] + [review("carol")]
        pages = [FakeResponse(page1, "https://api.github.test/p2"), FakeResponse(page2, "https://api.github.test/p3"),
                 FakeResponse(page3)]
        env = {"PR_NUMBER": "7", "GH_TOKEN": "t", "API_URL": "https://api.github.test",
               "REPOSITORY": "o/r", "PR_AUTHOR": "author"}
        with mock.patch.dict(os.environ, env), \
                mock.patch.object(run.urllib.request, "urlopen", side_effect=pages) as opened:
            self.assertEqual(run.approved_on(HEAD, None), "carol")
        self.assertEqual(opened.call_count, 3)

    def test_unreadable_page_approves_nothing(self):
        pages = [FakeResponse([review("carol")], "https://api.github.test/p2"), OSError("boom")]
        env = {"PR_NUMBER": "7", "GH_TOKEN": "t", "API_URL": "https://api.github.test",
               "REPOSITORY": "o/r", "PR_AUTHOR": "author"}
        with mock.patch.dict(os.environ, env), \
                mock.patch.object(run.urllib.request, "urlopen", side_effect=pages):
            self.assertIsNone(run.approved_on(HEAD, None))

    def test_locked_policy(self):
        self.assertIsNone(self.approved([review("carol", association="OWNER")], approvers=[]))



class FetchTests(unittest.TestCase):
    def test_lockfile_free_typescript_skips_the_network_container(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, vendor = root / "base", root / "head", root / "vendor"
            base.mkdir()
            head.mkdir()
            env = {"IMAGE": "img", "PROOFCI_LANGUAGE_BASE": "typescript", "PROOFCI_LANGUAGE_HEAD": "typescript"}
            with mock.patch.dict(os.environ, env, clear=True), \
                    mock.patch.object(run.subprocess, "run") as docker:
                run.fetch(base, head, "base", vendor)
            docker.assert_not_called()
            self.assertTrue(vendor.is_dir())

    def test_every_installer_lockfile_prevents_skipping_on_either_side(self):
        from proofci.typescript import LOCKFILES

        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            base.mkdir()
            head.mkdir()
            env = {"PROOFCI_LANGUAGE_BASE": "typescript", "PROOFCI_LANGUAGE_HEAD": "typescript"}
            with mock.patch.dict(os.environ, env, clear=True):
                for checkout in (base, head):
                    package = checkout / "package"
                    package.mkdir()
                    for name, _ in LOCKFILES:
                        with self.subTest(checkout=checkout.name, lockfile=name):
                            lock = package / name
                            lock.touch()
                            self.assertFalse(run.typescript_fetch_is_noop(base, head))
                            lock.unlink()

    def test_incomplete_lockfile_scan_keeps_the_network_container(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "nested").mkdir()
            with mock.patch.object(run.os, "scandir", side_effect=PermissionError):
                self.assertTrue(run.checkout_has_lockfile(root))
            with mock.patch.object(run, "MAX_LOCKFILE_SCAN_ENTRIES", 0):
                self.assertTrue(run.checkout_has_lockfile(root))

    def test_a_typescript_lockfile_keeps_the_network_container(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, vendor = root / "base", root / "head", root / "vendor"
            base.mkdir()
            head.mkdir()
            (head / "pnpm-lock.yaml").write_text("lockfileVersion: '9.0'\n")
            env = {"IMAGE": "img", "PROOFCI_LANGUAGE_BASE": "typescript", "PROOFCI_LANGUAGE_HEAD": "typescript"}
            with mock.patch.dict(os.environ, env, clear=True), \
                    mock.patch.object(run.subprocess, "run", return_value=mock.Mock(returncode=0)) as docker:
                run.fetch(base, head, "base", vendor)
            self.assertEqual(docker.call_count, 1)

    def test_unknown_or_mixed_language_keeps_the_network_container(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, vendor = root / "base", root / "head", root / "vendor"
            base.mkdir()
            head.mkdir()
            for base_language, head_language in (("unknown", "typescript"), ("rust", "typescript")):
                env = {"IMAGE": "img", "PROOFCI_LANGUAGE_BASE": base_language,
                       "PROOFCI_LANGUAGE_HEAD": head_language}
                with mock.patch.dict(os.environ, env, clear=True), \
                        mock.patch.object(run.subprocess, "run", return_value=mock.Mock(returncode=0)) as docker:
                    run.fetch(base, head, "base", vendor)
                self.assertEqual(docker.call_count, 1, (base_language, head_language))
                shutil.rmtree(vendor)

    def test_download_failure_stops_the_action(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.dict(os.environ, {"IMAGE": "img", "GITHUB_STEP_SUMMARY": f"{tmp}/summary.md"}), \
                mock.patch.object(run.subprocess, "run", return_value=mock.Mock(returncode=3)), \
                mock.patch("builtins.print") as printed:
            with self.assertRaises(SystemExit) as stopped:
                run.fetch(Path(tmp), Path(tmp), "base", Path(tmp) / "vendor")
            self.assertEqual(stopped.exception.code, 2)
            self.assertIn("proofci-runner fetch_seconds=", str(printed.call_args_list))
            self.assertIn("could not be downloaded", Path(f"{tmp}/summary.md").read_text())


class WorkspaceFreshnessTests(unittest.TestCase):
    def test_containers_write_as_the_host_user_without_weakening_the_sandbox(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            work = tmp / ".proofci"
            base, head, out = tmp / "base", tmp / "head", tmp / "out"
            commands = []

            def docker(command):
                commands.append(command)
                return mock.Mock(returncode=0)

            with mock.patch.object(run, "WORK", work), \
                    mock.patch.dict(os.environ, {"IMAGE": "img"}, clear=True), \
                    mock.patch.object(run.os, "getuid", return_value=1001), \
                    mock.patch.object(run.os, "getgid", return_value=1002), \
                    mock.patch.object(run.subprocess, "run", side_effect=docker):
                status, report = run.run_image(base, head, "base", out)

            self.assertEqual((status, report), (0, None))
            self.assertEqual(len(commands), 2)
            for command in commands:
                user = command.index("--user")
                self.assertEqual(command[user + 1], "1001:1002")
                self.assertIn("--read-only", command)
                self.assertIn("--cap-drop", command)
                self.assertNotIn("--privileged", command)
                mounts = [command[index + 1] for index, value in enumerate(command) if value == "-v"]
                self.assertIn(f"{base}:/base:ro", mounts)
                self.assertIn(f"{head}:/head:ro", mounts)
            check_mounts = [commands[1][index + 1] for index, value in enumerate(commands[1]) if value == "-v"]
            self.assertIn(f"{work / 'vendor-base'}:/vendor:ro", check_mounts)

    def test_check_failure_still_reports_its_elapsed_phase_timing(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            work = tmp / ".proofci"
            base, head, out = tmp / "base", tmp / "head", tmp / "out"
            results = [mock.Mock(returncode=0), mock.Mock(returncode=1)]
            with mock.patch.object(run, "WORK", work), \
                    mock.patch.dict(os.environ, {"IMAGE": "img"}, clear=True), \
                    mock.patch.object(run.subprocess, "run", side_effect=results), \
                    mock.patch("builtins.print") as printed:
                status, report = run.run_image(base, head, "base", out)
            self.assertEqual((status, report), (1, None))
            self.assertIn("proofci-runner fetch_seconds=", str(printed.call_args_list))
            self.assertIn("proofci-runner check_seconds=", str(printed.call_args_list))

    def test_successful_process_requires_a_passing_report(self):
        for report in (None, {"passed": False, "policy_changes": []}):
            with self.subTest(report=report), tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp)
                output = work / "outputs"
                with mock.patch.object(run, "WORK", work), \
                        mock.patch.dict(os.environ, {"GITHUB_OUTPUT": str(output)}, clear=True), \
                        mock.patch.object(run, "run_image", return_value=(0, report)), \
                        self.assertRaises(SystemExit) as stopped:
                    run.main()
                self.assertEqual(stopped.exception.code, 2)
                self.assertIn("passed=false", output.read_text().splitlines())

    def test_every_invocation_gets_and_reports_a_fresh_output_directory(self):
        report_document = json.dumps({"passed": True, "policy_changes": [], "guarantees": []})
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            work = tmp / ".proofci"
            step_output = tmp / "github-output"

            def docker(command):
                for index, value in enumerate(command):
                    if value == "-v" and command[index + 1].endswith(":/out"):
                        out = Path(command[index + 1][:-len(":/out")])
                        (out / "report.json").write_text(report_document)
                        (out / "summary.md").write_text("## ProofCI\n")
                return mock.Mock(returncode=0)

            env = {"IMAGE": "img", "GITHUB_OUTPUT": str(step_output)}
            with mock.patch.object(run, "WORK", work), \
                    mock.patch.dict(os.environ, env, clear=True), \
                    mock.patch.object(run.subprocess, "run", side_effect=docker):
                for _ in range(2):
                    with self.assertRaises(SystemExit) as stopped:
                        run.main()
                    self.assertEqual(stopped.exception.code, 0)

            report_dirs = sorted((work / "out").iterdir())
            self.assertEqual(len(report_dirs), 2)
            self.assertTrue(all((path / "report.json").exists() for path in report_dirs))
            reported = [line.removeprefix("report=") for line in step_output.read_text().splitlines()
                        if line.startswith("report=")]
            self.assertEqual(len(set(reported)), 2)
            self.assertTrue(all(line.endswith("report.json") for line in reported))

    def test_report_selection_is_explicit_and_cannot_fall_back_after_a_recheck_failure(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        steps = {step.get("id"): step for step in action["runs"]["steps"] if step.get("id")}
        result = steps["result"]
        self.assertEqual(result["env"]["APPROVED"], "${{ steps.approve.outputs.approved }}")
        self.assertEqual(result["env"]["BASE_PASSED"], "${{ steps.check-base.outputs.passed }}")
        self.assertEqual(result["env"]["HEAD_PASSED"], "${{ steps.check-head.outputs.passed }}")
        self.assertIn('if [ "$APPROVED" = true ]', result["run"])
        self.assertIn('passed="$HEAD_PASSED"', result["run"])
        self.assertIn('passed="$BASE_PASSED"', result["run"])
        self.assertEqual(action["outputs"]["passed"]["value"], "${{ steps.result.outputs.passed }}")
        set_result = next(step for step in action["runs"]["steps"] if step.get("name") == "Set ProofCI result")
        self.assertEqual(set_result["env"]["PASSED"], "${{ steps.result.outputs.passed }}")
        self.assertNotIn("steps.check-head.outputs.passed || steps.check-base.outputs.passed",
                         Path(__file__).parents[1].joinpath("action.yml").read_text())

    def test_publication_uses_only_the_selected_report_from_this_invocation(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        steps = {step.get("id"): step for step in action["runs"]["steps"] if step.get("id")}
        self.assertEqual(steps["approve"]["env"]["REPORT"], "${{ steps.check-base.outputs.report }}")
        comment = next(step for step in action["runs"]["steps"] if step.get("name") == "Post ProofCI report")
        self.assertEqual(comment["env"]["REPORT"], "${{ steps.result.outputs.report }}")
        self.assertIn("steps.result.outputs.report != ''", comment["if"])
        self.assertNotIn("hashFiles", comment["if"])
        upload = next(step for step in action["runs"]["steps"] if step.get("name") == "Keep the report")
        self.assertEqual(upload["with"]["path"], "${{ steps.result.outputs.report-dir }}")
        self.assertIn("steps.result.outputs.report-dir != ''", upload["if"])
        self.assertNotIn(".proofci/out/report.json", yaml.safe_dump([comment, upload]))

    def test_default_artifact_name_is_unique_per_action_call(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        steps = {step.get("id"): step for step in action["runs"]["steps"] if step.get("id")}
        self.assertIn("invocation=", steps["refs"]["run"])
        upload = next(step for step in action["runs"]["steps"] if step.get("name") == "Keep the report")
        self.assertIn("steps.refs.outputs.invocation", upload["with"]["name"])
        self.assertIn("must be unique", action["inputs"]["artifact-name"]["description"])

    def test_missing_report_cannot_approve_a_policy_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            step_output = Path(tmp) / "github-output"
            env = {"REPORT": "", "HEAD_SHA": HEAD, "GITHUB_OUTPUT": str(step_output)}
            with mock.patch.dict(os.environ, env, clear=True):
                approve_action.main()
            self.assertIn("approved=false\n", step_output.read_text())


class CommentTests(unittest.TestCase):
    def outside_code(self, text):
        lines = []
        fenced = False
        for line in text.splitlines():
            if line.startswith("```"):
                fenced = not fenced
                continue
            if not fenced:
                visible = []
                in_code = False
                for index, char in enumerate(line):
                    escaped = index > 0 and line[index - 1] == "\\"
                    if char == "`" and not escaped:
                        in_code = not in_code
                        continue
                    if not in_code:
                        visible.append(char)
                lines.append("".join(visible))
        return "\n".join(lines)

    def report(self):
        return {
            "passed": False, "policy_changes": [], "policy_source": "base",
            "guarantees": [{
                "target": "t", "guarantee": "g", "function": "f",
                "theorem": "th", "required": True, "status": "unproven",
                "reason": "<script>@everyone `spoof` [link]", "claim": "Do not @mention",
                "warnings": [], "strength": [],
            }],
        }

    def test_comment_neutralizes_report_markup_and_mentions(self):
        text = summary.comment(self.report(), "https://github.test/run")
        self.assertEqual(text.count(summary.COMMENT_MARKER), 1)
        self.assertIn("**Result: blocked**", text.splitlines()[0])
        outside = self.outside_code(text)
        self.assertNotIn("<script>", outside)
        self.assertNotIn("@everyone", outside)
        self.assertIn("@\u200b", text)
        self.assertIn("Full ProofCI details", text)

    def test_comment_preserves_code_values_but_neutralizes_claims(self):
        report = self.report()
        guarantee = report["guarantees"][0]
        guarantee.update({
            "function": "label_tagged",
            "theorem": "Array<number>",
            "claim": "@evil <img> [x](y)",
        })
        text = summary.comment(report, "https://github.test/run")
        self.assertIn("`label_tagged`", text)
        self.assertIn("`Array<number>`", text)
        self.assertNotIn("@evil", text)
        self.assertNotIn("<img>", text)
        self.assertNotIn("[x](y)", text)
        self.assertIn("@\u200bevil", text)
        self.assertIn("&lt;img&gt;", text)
        self.assertIn("\\[x\\](y)", text)

    def test_head_policy_alone_is_not_a_maintainer_approval(self):
        report = self.report() | {
            "policy_changes": ["contract changed"], "policy_source": "head", "policy_approved": False,
        }
        text = summary.markdown(report)
        self.assertIn("need maintainer approval", text)
        self.assertIn("carries no trusted maintainer-approval attestation", text)
        self.assertNotIn("Policy changes (approved)", text)
        untrusted_claim = report | {"policy_approved": True}
        self.assertNotIn("Policy changes (approved)", summary.markdown(untrusted_claim))
        trusted_no = summary.markdown(untrusted_claim, {"policy_approved": False})
        self.assertIn("carries no trusted maintainer-approval attestation", trusted_no)
        trusted_yes = summary.markdown(report, {"policy_approved": True})
        self.assertIn("Policy changes (approved)", trusted_yes)
        trusted_base = summary.markdown(report, {"policy": "base", "policy_approved": False})
        self.assertIn("are not approved until a maintainer approves them", trusted_base)
        self.assertNotIn("were evaluated with the pull request's own policy", trusted_base)

    def test_reviewer_summary_names_first_relevant_claim_and_does_not_double_count(self):
        report = self.report()
        report["guarantees"] = [
            report["guarantees"][0] | {"target": "verified-target", "status": "verified",
                                       "claim": "verified claim", "assumes": ["assumption one"]},
            report["guarantees"][0] | {"target": "failing-target", "status": "unproven",
                                       "claim": "first failing claim", "assumes": ["assumption one"],
                                       "effects": ["effect one"]},
        ]
        report["functions"] = [
            {"function": "proved.ts::a", "status": "proved", "reason": "", "warnings": []},
            {"function": "tested.ts::b", "status": "tested", "reason": "", "warnings": [],
             "assumptions": ["assumption one", "effect one"]},
            {"function": "uncompared.ts::c", "status": "tested", "not_compared": "not translated",
             "reason": "", "warnings": []},
            {"function": "failed.ts::d", "status": "failed", "reason": "", "warnings": []},
        ]
        report["behavior"] = [
            {"function": "a", "compared": True, "differences": [], "count": 0, "tested": 10, "accepted": True},
            {"function": "b", "compared": True, "differences": ["x"], "count": 1, "tested": 10, "accepted": False},
            {"function": "c", "compared": False, "count": 0, "reason": "new", "accepted": False},
        ]
        text = summary.markdown(report)
        self.assertIn("first relevant guarantee: `failing-target/g` — first failing claim", text)
        self.assertIn("1 proved, 1 tested but not proved, 1 neither proved nor compared, 1 failed", text)
        self.assertIn("2 compared, 1 differ, 1 not compared across 20 generated input cases", text)
        section = text.split("### Reviewer summary", 1)[1].split("| | Guarantee |", 1)[0]
        self.assertEqual(section.count("assumption one"), 1)
        self.assertIn("effect one", section)

    def test_hostile_strings_stay_in_their_markdown_context(self):
        hostile = "a_b\n\n@evil <img src=x> | ``` [x](y)"
        report = self.report()

        def fill(value):
            if isinstance(value, dict):
                return {key: fill(item) for key, item in value.items()}
            if isinstance(value, list):
                return [fill(item) for item in value]
            return hostile if isinstance(value, str) else value

        report = fill(report)
        text = summary.comment(report, "https://github.test/run")
        outside = self.outside_code(text)
        self.assertNotIn("@evil", outside.replace("@\u200bevil", ""))
        self.assertNotIn("<img", outside)
        table = next(line for line in text.splitlines() if line.startswith("| | Guarantee |"))
        self.assertEqual(table.count("|"), 8)
        data = next(line for line in text.splitlines() if line.startswith("| ") and "a_b" in line)
        self.assertEqual(data.count("|") - data.count(r"\|"), 8)
        self.assertIn("`a_b ", text)

    def test_diagnostics_and_code_fences_cannot_add_markers_or_literal_escapes(self):
        report = self.report()
        report["guarantees"][0].update({
            "reason": "diagnostic <!-- proofci-report-comment --> @evil",
            "statement": "x | y",
            "statement_view": "f(x)\n\n@evil `spoof` <img> | ``` [x](y)",
            "hypotheses": ["h | i"],
        })
        report["guarantees"].append(dict(report["guarantees"][0], guarantee="g2", reason="other"))
        text = summary.comment(report, "https://github.test/run")
        self.assertEqual(text.count(summary.COMMENT_MARKER), 1)
        self.assertNotIn("proofci-report-comment -->", text.split(summary.COMMENT_MARKER, 1)[0])
        self.assertIn("x | y", text)
        self.assertNotIn("x \\| y", text)
        # statement_view is code context: one line inside backticks, ` stripped,
        # and no raw markup/mention leaks outside them.
        view = next(line for line in text.splitlines() if "the statement" in line)
        self.assertIn("`f(x) @evil 'spoof' <img> | ''' [x](y)`", view)
        outside = self.outside_code(text)
        self.assertNotIn("<img>", outside)
        self.assertNotIn("spoof`", outside)

    def test_comment_is_bounded(self):
        report = self.report()
        report["guarantees"][0]["reason"] = "x" * 100000
        with mock.patch.object(summary, "COMMENT_LIMIT", 300):
            text = summary.comment(report, "https://github.test/run")
        self.assertLessEqual(len(text), 400)
        self.assertIn("Report truncated", text)

    def test_missing_report_is_a_blocked_verdict(self):
        text = summary.comment({
            "passed": False, "policy_changes": [], "policy_source": "base",
            "guarantees": [], "notes": [], "error": True,
        }, "https://github.test/run")
        self.assertIn("could not produce a report", text)

    def test_check_step_has_no_token_or_pr_metadata(self):
        action = Path(__file__).parents[1].joinpath("action.yml").read_text()
        check = action.split("id: check-base", 1)[1].split("id: approve", 1)[0]
        self.assertNotIn("GH_TOKEN:", check)
        self.assertNotIn("PR_NUMBER:", check)
        self.assertNotIn("PR_AUTHOR:", check)
        self.assertIn("PROOFCI_POLICY: base", check)
        self.assertIn("PROOFCI_LANGUAGE_BASE: ${{ steps.language.outputs.base }}", check)
        self.assertIn("PROOFCI_LANGUAGE_HEAD: ${{ steps.language.outputs.head }}", check)

    def test_comment_failure_cannot_change_verdict(self):
        action = Path(__file__).parents[1].joinpath("action.yml").read_text()
        publish = action.split("name: Post ProofCI report", 1)[1].split("name: Keep the report", 1)[0]
        self.assertIn("continue-on-error: true", publish)
        self.assertIn("verification result is unchanged", publish)

    def test_existing_marker_is_updated(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            report.write_text(json.dumps(self.report()))
            calls = []

            def fake_request(method, url, token, payload=None, with_headers=False):
                calls.append((method, url, payload))
                if url.endswith("/user"):
                    return {"login": "github-actions[bot]"}
                if method == "GET":
                    return ([{"id": 42, "body": "old " + comment_marker("."),
                              "user": {"login": "github-actions[bot]"}}], {})
                return {}

            env = {
                "GH_TOKEN": "secret", "API_URL": "https://api.github.test",
                "REPOSITORY": "o/r", "PR_NUMBER": "7", "REPORT": str(report),
                "SERVER_URL": "https://github.test", "RUN_ID": "9",
            }
            with mock.patch.dict(os.environ, env), mock.patch.object(comment_action, "request", side_effect=fake_request):
                comment_action.main()
            self.assertEqual([call[0] for call in calls], ["GET", "GET", "PATCH"])
            self.assertNotIn("secret", json.dumps(calls))

    def test_default_token_does_not_query_user_identity(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            report.write_text(json.dumps(self.report()))
            calls = []

            def fake_request(method, url, token, payload=None, with_headers=False):
                calls.append((method, url, payload))
                if method == "GET":
                    return ([{"id": 42, "body": "old " + comment_marker("."),
                              "user": {"login": "github-actions[bot]", "type": "Bot"}}], {})
                return {}

            env = {
                "GH_TOKEN": "secret", "DEFAULT_TOKEN": "true",
                "API_URL": "https://api.github.test", "REPOSITORY": "o/r",
                "PR_NUMBER": "7", "REPORT": str(report),
                "SERVER_URL": "https://github.test", "RUN_ID": "9",
            }
            with mock.patch.dict(os.environ, env), \
                    mock.patch.object(comment_action, "request", side_effect=fake_request):
                comment_action.main()
            self.assertEqual([call[0] for call in calls], ["GET", "PATCH"])


if __name__ == "__main__":
    unittest.main()
