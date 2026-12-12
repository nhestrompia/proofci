"""Conservative Rust crate discovery for `proofci init`."""

import tempfile
import unittest
from pathlib import Path

from proofci import rust


def write_crate(root, name="cap-rules", cargo_extra="", source=True):
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n' + cargo_extra)
    if source:
        (root / "src" / "lib.rs").write_text("pub fn f(x: u64) -> u64 { x }\n")


class CrateDiscovery(unittest.TestCase):
    def tempdir(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_relative_paths_stay_posix_and_inside_the_repository(self):
        self.assertEqual(rust.relative_path("crates/one"), "crates/one")
        for bad in ("../outside", "/tmp", "crates\\one", ""):
            with self.subTest(bad=bad):
                with self.assertRaises(rust.DiscoveryError):
                    rust.relative_path(bad)

    def test_default_and_custom_library_shapes(self):
        root = self.tempdir()
        write_crate(root)
        self.assertEqual(rust.probe_cargo(root / "Cargo.toml"), ("cap-rules", "src/lib.rs"))

        custom = self.tempdir()
        write_crate(custom, cargo_extra='\n[lib]\npath = "rust/library.rs"\n', source=False)
        (custom / "rust").mkdir()
        (custom / "rust" / "library.rs").write_text("pub fn f(x: u64) -> u64 { x }\n")
        self.assertEqual(rust.probe_cargo(custom / "Cargo.toml"), ("cap-rules", "rust/library.rs"))

    def test_unsupported_shapes_are_refused(self):
        cases = (
            ("proc-macro", '\n[lib]\nproc-macro = true\n', "procedural macro"),
            ("custom-name", '\n[lib]\nname = "other"\n', "custom \\[lib\\] name"),
            ("no-lib", '\n[lib]\ncrate-type = ["cdylib"]\n', "lib` or `rlib"),
        )
        for name, extra, expected in cases:
            with self.subTest(name):
                root = self.tempdir()
                write_crate(root, cargo_extra=extra)
                with self.assertRaisesRegex(rust.DiscoveryError, expected):
                    rust.probe_cargo(root / "Cargo.toml")

    def test_discovery_finds_workspace_members_not_the_workspace_root(self):
        root = self.tempdir()
        (root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["crates/one"]\n')
        member = root / "crates" / "one"
        write_crate(member, "one")
        candidates, problems = rust.find_libraries(root)
        self.assertEqual(candidates, ["crates/one"])
        self.assertTrue(any("workspace root" in problem for problem in problems))

    def test_discovery_does_not_follow_symlinked_directories(self):
        tmp = self.tempdir()
        repo = tmp / "repo"
        outside = tmp / "outside"
        repo.mkdir()
        write_crate(outside)
        (repo / "linked").symlink_to(outside, target_is_directory=True)
        self.assertEqual(rust.find_libraries(repo), ([], []))
        with self.assertRaisesRegex(rust.DiscoveryError, "symbolic link"):
            rust.crate_dir(repo, "linked")


if __name__ == "__main__":
    unittest.main()
