#!/usr/bin/env python3
"""Real subprocess coverage for scoped inspection, trace dispatch, and smoke input."""

import json
import os
import selectors
import signal
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import agent_review as review
import agent_review_smoke as smoke


class OperationsTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve() / "checkout with ' spaces"
        self.root.mkdir()
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.project = self.root / "projects/demo"
        (self.project / "tools/trace").mkdir(parents=True)
        (self.project / "project.conf").write_text('PROJECT="demo"\n')
        self.source = self.project / "source file.asm"
        self.source.write_text("Actor:\n    JSR Actor\nOtherActor:\n    JMP @@done\n@@done:\n    JSR ActorX\n")
        self.driver = self.project / "tools/trace/run_probe.py"
        self.driver.write_text(
            "import json, os, sys\nfrom pathlib import Path\n"
            "Path('invocations.jsonl').open('a').write(json.dumps(sys.argv[1:])+'\\n')\n"
            "print(json.dumps({'cwd':os.getcwd(),'args':sys.argv[1:]}))\n"
            "sys.exit(7 if '--fail' in sys.argv else 0)\n"
        )
        self.command = review.script_argv(self.root)
        self.spec = {"inspection": {"path": "projects/demo/source file.asm", "symbols": ["Actor", "@@done"]},
                     "trace": {"driver": "run_probe.py", "arguments": ["--scenario", "fixture with spaces"]}}

    def run_command(self, *args, expected=0):
        result = subprocess.run([*self.command, *args], cwd=self.temp.name, text=True, capture_output=True, timeout=15)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def ready_review(self):
        def commit(subject):
            subprocess.run(["git", "add", "projects"], cwd=self.root, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                            "commit", "--no-gpg-sign", "-qm", subject], cwd=self.root, check=True)
            return review.git_commit("HEAD", self.root)

        other = self.root / "projects/demo_extra"
        other.mkdir()
        (other / "project.conf").write_text("PROJECT=demo_extra\n")
        base = commit("initial")
        self.source.write_text("FirstChange:\n")
        commit("first change")
        self.source.write_text("SecondChange:\n")
        (self.project / "notes.md").write_text("Project note\n")
        (other / "notes.md").write_text("Other project\n")
        head = commit("second change")
        state = dict(project="demo", status="READY_FOR_REVIEW", run_id="demo-pass",
                     review_base=base, review_head=head)
        review.write_state(self.root, state)
        return state

    def test_review_git_reads_only_committed_project_and_review_range(self):
        state = self.ready_review()
        self.source.write_text("Uncommitted:\n")
        subprocess.run(["git", "config", "diff.external", "false"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "diff.test.textconv", "false"], cwd=self.root, check=True)
        (self.root / ".gitattributes").write_text("*.asm diff=test\n")
        def snapshot():
            return {p: p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        before = snapshot()
        for verb in ("diff", "show"):
            patch = self.run_command("review-git", "demo", verb).stdout
            self.assertIn("+SecondChange:", patch)
            self.assertIn("-Actor:" if verb == "diff" else "-FirstChange:", patch)
            self.assertIn("+Project note", patch)
            self.assertNotIn("Other project", patch)
            self.assertNotIn("Uncommitted:", patch)
            single = self.run_command("review-git", "demo", verb, "projects/demo/source file.asm").stdout
            self.assertIn("+SecondChange:", single)
            self.assertNotIn("+Project note", single)
        log = self.run_command("review-git", "demo", "log").stdout
        self.assertEqual([line.split(" ", 1)[1] for line in log.splitlines()], ["second change", "first change"])
        self.assertEqual(before, snapshot())
        review.write_state(self.root, dict(state, status="READY_FOR_REREVIEW", project="demo_extra"))
        patch = self.run_command("review-git", "demo_extra", "diff").stdout
        self.assertIn("+Other project", patch)
        self.assertNotIn("+Project note", patch)

    def test_review_git_rejects_overrides_stale_state_and_foreign_paths(self):
        state = self.ready_review()
        for suffix in (["reset"], ["diff", "HEAD"], ["log", "--output=out"], ["show", "--ext-diff"],
                       ["diff", "--repo", str(self.root)], ["diff", "projects/demo/../demo_extra/notes.md"],
                       ["show", "projects/demo_extra/notes.md"], ["log", "projects/demo/*"]):
            with self.subTest(suffix=suffix):
                self.run_command("review-git", "demo", *suffix, expected=2)
        self.assertFalse((self.root / "out").exists())
        for change, reason in (({"project": "demo_extra"}, "ready review"), ({"status": "APPROVED"}, "ready review"),
                               ({"review_base": "--output=out"}, "full commit IDs"),
                               ({"review_head": state["review_base"]}, "must be checked out")):
            with self.subTest(change=change):
                review.write_state(self.root, dict(state, **change))
                result = self.run_command("review-git", "demo", "diff", expected=2)
                self.assertIn(reason, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_search_reads_whole_tokens_from_another_cwd_without_writes(self):
        before = {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob('*') if p.is_file()}
        result = self.run_command("find-project-symbols", "demo", "projects/demo/source file.asm", "Actor", "@@done")
        matches = json.loads(result.stdout)["matches"]
        self.assertEqual([m["line"] for m in matches], [1, 2, 4, 5])
        self.assertEqual(before, {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob('*') if p.is_file()})
        self.assertEqual(json.loads(self.run_command("find-project-symbols", "demo", "projects/demo/source file.asm", "Absent").stdout)["matches"], [])

    def test_search_refuses_other_projects_paths_symlinks_and_non_symbols(self):
        outside = self.root / "outside.asm"
        outside.write_text("Actor:\n")
        (self.project / "link.asm").symlink_to(outside)
        (self.project / "binary.asm").write_bytes(b'\xff')
        for path in (str(self.source), "projects/other/file.asm", "projects/demo/../demo/source file.asm",
                     "projects/demo/link.asm", "projects/demo/binary.asm", "projects/demo", "projects/demo/missing.asm"):
            with self.subTest(path=path):
                self.run_command("find-project-symbols", "demo", path, "Actor", expected=2)
        for symbol in (".*", "Actor; touch injected", "Actor\nOther", "--repo", "--pre=touch"):
            with self.subTest(symbol=symbol):
                self.run_command("find-project-symbols", "demo", "projects/demo/source file.asm", symbol, expected=2)
        self.assertFalse((self.root / "injected").exists())

    def test_search_requires_project_configuration(self):
        (self.project / "project.conf").unlink()
        result = self.run_command("find-project-symbols", "demo", "projects/demo/source file.asm", "Actor", expected=2)
        self.assertIn("project.conf", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_trace_preserves_arguments_runs_from_root_repeats_and_propagates_failure(self):
        arguments = ["--scenario", "value with spaces", "$(touch injected)", "--repo", "/not-an-override"]
        for _ in range(2):
            result = self.run_command("trace-project", "demo", "run_probe.py", "--", *arguments)
            self.assertEqual(json.loads(result.stdout), {"cwd": str(self.root), "args": arguments})
        invocations = (self.root / "invocations.jsonl").read_text().splitlines()
        self.assertEqual([json.loads(line) for line in invocations], [arguments, arguments])
        self.assertFalse((self.root / "injected").exists())
        self.run_command("trace-project", "demo", "run_probe.py", "--", "--fail", expected=7)

    def test_trace_preserves_a_literal_leading_separator(self):
        for arguments in ([], ["--"], ["--", "z"], ["--", "--", "z"]):
            with self.subTest(arguments=arguments):
                result = self.run_command("trace-project", "demo", "run_probe.py", "--", *arguments)
                self.assertEqual(json.loads(result.stdout)["args"], arguments)

    @unittest.skipUnless(os.name == "posix", "POSIX process and signal semantics")
    def test_trace_replaces_helper_and_preserves_signal_status(self):
        self.driver.write_text(
            "import os, signal, sys\n"
            "if '--kill' in sys.argv: os.kill(os.getpid(), signal.SIGKILL)\n"
            "print(os.getpid(), flush=True)\n"
            "signal.pause()\n"
        )
        process = subprocess.Popen(
            [*self.command, "trace-project", "demo", "run_probe.py"],
            cwd=self.temp.name, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, start_new_session=True,
        )
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                self.assertTrue(selector.select(timeout=5), "trace driver did not start")
            driver_pid = int(process.stdout.readline())
            self.assertEqual(driver_pid, process.pid, "trace driver must replace the helper process")
            process.terminate()
            process.communicate(timeout=5)
            self.assertEqual(process.returncode, -signal.SIGTERM)
        finally:
            # A child-process regression must not leave the fixture driver alive.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.communicate(timeout=5)
        self.run_command("trace-project", "demo", "run_probe.py", "--", "--kill", expected=-signal.SIGKILL)

    def test_trace_refuses_non_drivers_and_symlinked_files_or_directories_before_execution(self):
        outside = self.root / "run_outside.py"
        outside.write_bytes(self.driver.read_bytes())
        (self.driver.parent / "run_link.py").symlink_to(outside)
        (self.driver.parent / "helper.py").write_bytes(self.driver.read_bytes())
        (self.driver.parent / "analyze_probe.py").write_bytes(self.driver.read_bytes())
        for driver in (str(self.driver), "../run_probe.py", "run_link.py", "run_missing.py", "-c", "helper.py", "analyze_probe.py"):
            with self.subTest(driver=driver):
                self.run_command("trace-project", "demo", driver, "--", expected=2)
        # A directory symlink must not turn an approved project into a different one.
        other = self.root / "projects/alias"
        other.symlink_to(self.project, target_is_directory=True)
        self.run_command("trace-project", "alias", "run_link.py", "--", expected=2)
        self.assertFalse((self.root / "invocations.jsonl").exists())

    def test_analysis_dispatch_preserves_arguments_and_failure(self):
        (self.driver.parent / "analyze_probe.py").write_bytes(self.driver.read_bytes())
        arguments = ["--", "$(touch injected)", "space in input", "--repo", "/elsewhere"]
        for _ in range(2):
            result = self.run_command("analyze-project", "demo", "analyze_probe.py", "--", *arguments)
            self.assertEqual(json.loads(result.stdout), {"cwd": str(self.root), "args": arguments})
        self.run_command("analyze-project", "demo", "analyze_probe.py", "--", "--fail", expected=7)
        self.assertFalse((self.root / "injected").exists())

    def test_analysis_refuses_wrong_names_paths_and_projects_before_execution(self):
        analyzer = self.driver.parent / "analyze_probe.py"
        analyzer.write_bytes(self.driver.read_bytes())
        (self.driver.parent / "analyze_link.py").symlink_to(analyzer)
        (self.driver.parent / "analyze_directory.py").mkdir()
        for name in ("run_probe.py", "../analyze_probe.py", str(analyzer), "analyze_link.py",
                     "analyze_missing.py", "analyze_directory.py", "analyze_probe.py/", "-c"):
            with self.subTest(name=name):
                self.run_command("analyze-project", "demo", name, expected=2)
        (self.project / "project.conf").unlink()
        self.run_command("analyze-project", "demo", "analyze_probe.py", expected=2)
        self.assertFalse((self.root / "invocations.jsonl").exists())

    def test_reviewer_smoke_runs_analysis_and_capture_without_competing_emulator(self):
        (self.driver.parent / "analyze_probe.py").write_bytes(self.driver.read_bytes())
        spec = {**self.spec, "trace_role": "reviewer",
                "analysis": {"driver": "analyze_probe.py", "arguments": ["capture with spaces"]}}
        path = self.root / "smoke.json"
        path.write_text(json.dumps(spec))
        self.assertEqual(smoke.load_spec(self.root, "demo", path), spec)
        prompt = smoke.prompt(self.root, "demo", "reviewer", spec)
        self.assertEqual(prompt.count(" analyze-project demo "), 2)
        self.assertEqual(prompt.count(" trace-project demo "), 2)
        self.assertLess(prompt.index(" analyze-project demo "), prompt.index(" trace-project demo "))
        self.assertIn("Stop at the first failed command", prompt)
        self.assertIn("each analysis's result and output path", prompt)
        other = smoke.prompt(self.root, "demo", "implementer", spec)
        self.assertEqual(other.count(" find-project-symbols demo "), 2)
        self.assertNotIn(" trace-project demo ", other)
        for change in ({"trace_role": "both"}, {"analysis": []},
                       {"analysis": {"driver": "run_probe.py", "arguments": []}},
                       {"analysis": {"driver": "analyze_probe.py", "arguments": ["--help"]}}):
            path.write_text(json.dumps({**spec, **change}))
            with self.subTest(change=change), self.assertRaises(review.UserError):
                smoke.load_spec(self.root, "demo", path)

    def test_smoke_spec_validates_real_inputs_and_generates_repeated_standalone_commands(self):
        path = self.root / "smoke.json"
        path.write_text(json.dumps(self.spec))
        self.assertEqual(smoke.load_spec(self.root, "demo", path), self.spec)
        for role, operation in (("reviewer", "find-project-symbols"), ("implementer", "trace-project")):
            prompt = smoke.prompt(self.root, "demo", role, self.spec)
            self.assertEqual(prompt.count(f" {operation} demo "), 2)
            self.assertIn("checkout-status", prompt)
            self.assertIn("Keep the launcher's permission mode unchanged", prompt)
            self.assertIn("No semantic pass starts", prompt)
            self.assertIn("does not certify absence of human intervention", prompt)
        for bad in ({}, [], {**self.spec, "command": "sh"},
                    {**self.spec, "inspection": {"path": "projects/demo/source file.asm", "symbols": ["Absent"]}},
                    {**self.spec, "trace": {"driver": "run_probe.py", "arguments": ["--help"]}},
                    {**self.spec, "trace": {"driver": "run_probe.py", "arguments": "--scenario bad"}}):
            path.write_text(json.dumps(bad))
            with self.subTest(bad=bad), self.assertRaises(review.UserError):
                smoke.load_spec(self.root, "demo", path)


if __name__ == "__main__":
    unittest.main()
