"""Exercise the installed hook only in fresh disposable repositories."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


INSTALL = Path(__file__).resolve().parents[1] / "scripts/install_projects_rebase_hook.py"


class RebaseHookTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.repo = Path(scratch.name) / "clone with spaces"
        self.repo.mkdir()
        self.env = {"PATH": os.environ["PATH"], "HOME": scratch.name, "GIT_CONFIG_NOSYSTEM": "1",
                    "GIT_TERMINAL_PROMPT": "0", "GIT_EDITOR": "true"}
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "tag.gpgSign", "true")
        self.commit("shared", "base")
        self.git("switch", "-qc", "projects")
        self.commit("local", "review")
        self.old = self.git("rev-parse", "HEAD")
        self.tag = "archive/projects-before-rebase-" + self.old
        self.git("switch", "-q", "main")
        self.commit("shared", "upstream")
        self.hooks = self.repo / ".git/hooks"
        self.hooks.mkdir(exist_ok=True)
        self.hook = self.hooks / "pre-rebase"

    def invoke(self, *args, fail=False, cwd=None):
        p = subprocess.run(args, cwd=cwd or self.repo, env=self.env,
                           capture_output=True, text=True, timeout=15)
        self.assertEqual(p.returncode != 0, fail, (args, p.stdout, p.stderr))
        return p.stderr.strip() if fail else p.stdout.strip()

    def git(self, *args, **kwargs):
        return self.invoke("git", *args, **kwargs)

    def install(self, **kwargs):
        return self.invoke(sys.executable, "-I", str(INSTALL), **kwargs)

    def commit(self, file, text):
        (self.repo / file).write_text(text + "\n")
        self.git("add", file)
        self.git("commit", "-qm", text)

    def test_current_branch_retains_original_chain_without_reflogs(self):
        self.install()
        self.git("switch", "-q", "projects")
        self.git("rebase", "main")
        self.assertNotEqual(self.git("rev-parse", "HEAD"), self.old)
        self.assertEqual(self.git("tag", "--list"), self.tag)
        self.assertEqual(self.git("cat-file", "-t", self.tag), "commit")
        self.assertEqual(self.git("rev-parse", self.tag), self.old)
        self.assertIn(self.old, self.git("rev-list", "--all").splitlines())
        self.assertEqual(self.git("show", self.tag + ":local"), "review")

    def test_explicit_projects_from_another_branch_and_existing_identical_tag(self):
        self.install()
        self.git("tag", "--no-sign", self.tag, self.old)
        self.git("rebase", "main", "projects")
        self.assertNotEqual(self.git("rev-parse", "projects"), self.old)
        self.assertEqual(self.git("tag", "--list"), self.tag)
        self.assertEqual(self.git("rev-parse", self.tag), self.old)

    def test_linked_worktree_installs_in_common_dir_and_archives_explicit_target(self):
        linked = self.repo.parent / "linked"
        self.git("worktree", "add", "-q", "--detach", str(linked))
        self.install(cwd=linked)
        self.assertTrue(self.hook.is_file())
        self.git("rebase", "main", "projects")
        self.assertEqual(self.git("rev-parse", self.tag), self.old)

    def test_other_explicit_branch_and_detached_head_do_not_tag_projects(self):
        self.install()
        self.git("branch", "projects-copy", "projects")
        self.git("switch", "-q", "projects")
        self.git("rebase", "main", "projects-copy")
        self.git("switch", "-q", "--detach", self.old)
        self.git("rebase", "main")
        self.assertEqual(self.git("tag", "--list"), "")
        self.assertEqual(self.git("rev-parse", "projects"), self.old)

    def test_conflicting_tag_blocks_rewrite_and_preserves_both_refs(self):
        self.install()
        self.git("tag", "--no-sign", self.tag, "main")
        error = self.git("rebase", "main", "projects", fail=True)
        self.assertIn(self.tag, error)
        self.assertEqual(self.git("rev-parse", "projects"), self.old)
        self.assertEqual(self.git("rev-parse", self.tag), self.git("rev-parse", "main"))

    def test_conflicted_rebase_already_has_tag_and_abort_keeps_it(self):
        self.install()
        self.commit("local", "different")
        self.git("rebase", "main", "projects", fail=True)
        self.assertEqual(self.git("rev-parse", self.tag), self.old)
        self.git("rebase", "--abort")
        self.assertEqual(self.git("rev-parse", "HEAD"), self.old)
        self.assertEqual(self.git("rev-parse", self.tag), self.old)

    def test_install_respects_custom_location_symlinks_and_other_hooks(self):
        self.git("config", "core.hooksPath", "elsewhere")
        self.assertIn("core.hooksPath", self.install(fail=True))
        self.assertFalse(self.hook.exists())
        self.git("config", "--unset", "core.hooksPath")
        other = self.hooks / "pre-push"
        other.write_text("preserve")
        self.hook.symlink_to(other)
        self.assertIn("symlink", self.install(fail=True))
        self.hook.unlink()
        self.hook.write_text("existing")
        self.assertIn("refused", self.install(fail=True))
        self.assertEqual(self.hook.read_text(), "existing")
        self.hook.unlink()
        self.install()
        self.install()
        self.assertEqual(other.read_text(), "preserve")


if __name__ == "__main__":
    unittest.main()
