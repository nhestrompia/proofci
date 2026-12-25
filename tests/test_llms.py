"""llms.txt, the README prompt and the skill name every command and MCP tool,
so the agent-facing guides cannot drift from the CLI."""

import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from proofci import cli, mcp  # noqa: E402

LLMS = ROOT / "llms.txt"
REPO_URL = "https://github.com/nhestrompia/proofci/blob/main/"


def subcommands():
    parser = cli.build_parser()
    action = next(a for a in parser._actions if a.__class__.__name__ == "_SubParsersAction")
    return list(action.choices)


def tool_names():
    with tempfile.TemporaryDirectory() as tmp:
        server = mcp.Server(None, None, roots=[tmp], cache_dir=Path(tmp) / "cache")
        try:
            return list(server.tools)
        finally:
            server.pool.shutdown()


class LlmsTxtTests(unittest.TestCase):
    def setUp(self):
        self.text = LLMS.read_text()

    def test_every_subcommand_has_a_one_line_entry(self):
        lines = self.text.split("## Commands", 1)[1].split("\n## ", 1)[0].splitlines()
        documented = {m.group(1) for line in lines if (m := re.match(r"- `proofci ([a-z-]+)`: \S", line))}
        self.assertEqual(documented, set(subcommands()))

    def test_the_trust_model_and_workflow_are_there(self):
        for needle in ("tested, not proved", "not compared", "protected base branch", "policy.approvers",
                       "proofci init", "Contract.lean", "proofci dev", "proofci local", "proofci explain",
                       "--replay"):
            self.assertIn(needle, self.text)
        trust = self.text.split("## Trust model", 1)[1].split("\n## ", 1)[0]
        self.assertEqual(len([line for line in trust.splitlines() if line.startswith("- ")]), 5)

    def test_mcp_line_names_every_tool(self):
        line = next(line for line in self.text.splitlines() if line.startswith("- `proofci mcp`"))
        for name in tool_names():
            self.assertRegex(line, rf"\b{name}\b")

    def test_links_point_at_files_that_exist(self):
        links = re.findall(r"\]\((https://[^)]+)\)", self.text)
        self.assertTrue(links)
        for link in links:
            self.assertTrue(link.startswith(REPO_URL), link)
            relative = link[len(REPO_URL):].split("#", 1)[0]
            self.assertTrue((ROOT / relative).is_file(), relative)
        for name in ("SKILL.md", "commands.md", "contracts.md", "proving.md", "report.md", "typescript-subset.md"):
            self.assertIn(name, self.text)


class AgentPromptTests(unittest.TestCase):
    def test_readme_has_the_paste_prompt(self):
        readme = (ROOT / "README.md").read_text()
        self.assertIn("Paste this into your coding agent", readme)
        self.assertIn("https://raw.githubusercontent.com/nhestrompia/proofci/main/llms.txt", readme)
        self.assertIn("proofci skill --install", readme)

    def test_skill_and_agent_docs_name_every_mcp_tool(self):
        skill = (ROOT / "docs" / "skills" / "proofci" / "SKILL.md").read_text()
        tools = skill.split("## Tools", 1)[1].split("\n## ", 1)[0]
        commands = (ROOT / "docs" / "skills" / "proofci" / "reference" / "commands.md").read_text()
        for name in tool_names():
            self.assertIn(f"`{name}`", tools)
            self.assertIn(f"`{name}`", commands)
        self.assertIn("claude mcp add proofci -- proofci mcp", tools)
        agents = (ROOT / "docs" / "agents.md").read_text()
        self.assertIn('"args": ["mcp"]', agents)


if __name__ == "__main__":
    unittest.main()
