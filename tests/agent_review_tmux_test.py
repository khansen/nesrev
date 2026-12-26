#!/usr/bin/env python3
"""Launcher preflight, transport setup, and startup ordering tests."""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import shlex
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import agent_review_tmux as launcher
import agent_review as review
import reference_tools as refs


class LauncherTests(unittest.TestCase):
    def test_live_checkout_inspection_is_in_startup_kickoff_and_handoffs(self):
        expected = review.script_command(self.root) + " checkout-status"
        self.assertIn(expected, launcher.kickoff(self.root, "demo", "One pass"))
        for role in launcher.ROLES:
            self.assertIn(expected, launcher.bootstrap(role, "demo", self.root, self.root / "task.md"))
        for role, status in (("reviewer", "READY_FOR_REVIEW"), ("implementer", "CHANGES_REQUESTED"),
                             ("implementer", "APPROVED")):
            state = dict(project="demo", run_id="demo-pass-1", round=1, max_rounds=3,
                         status=status, review_base="base", review_head="head", packet="packet.md")
            self.assertIn(expected, review.render_prompt(self.root, state, role))
            if role == "reviewer":
                for verb in ("diff", "log", "show"):
                    self.assertIn(f"review-git demo {verb}", review.render_prompt(self.root, state, role))

    def test_project_operations_guidance_reaches_both_roles_and_all_handoffs(self):
        prompts = [launcher.kickoff(self.root, "demo", "One pass")]
        prompts.extend(launcher.bootstrap(role, "demo", self.root, self.root / "task.md") for role in launcher.ROLES)
        for role, status in (("reviewer", "READY_FOR_REVIEW"), ("implementer", "CHANGES_REQUESTED"),
                             ("implementer", "APPROVED")):
            state = dict(project="demo", run_id="demo-pass-1", round=1, max_rounds=3,
                         status=status, review_base="base", review_head="head", packet="packet.md")
            prompts.append(review.render_prompt(self.root, state, role))
        self.assertIn("reviewers may independently replay bounded evidence scenarios", prompts[0])
        for prompt in prompts:
            self.assertIn("commit_gpg_sign", prompt)
            self.assertIn("stop before committing", prompt)
            self.assertIn("native read/search tools only when available in this session", prompt)
            self.assertIn("works without a native Grep tool", prompt)
            self.assertIn("find-project-symbols demo", prompt)
            self.assertIn("trace-project demo", prompt)
            self.assertIn("analyze-project demo", prompt)
            self.assertIn("Keep commands that may prompt separate", prompt)
        self.assertIn("approval requests from confirmed prompts", review.LEARNING_CANDIDATE_GUIDANCE)
        for prompt in (prompts[0], *prompts[3:5]):
            self.assertIn("Say unknown when the harness does not expose whether a human approved", prompt)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = (Path(self.temp.name) / "checkout with spaces ' and $dollars").resolve()
        self.root.mkdir()
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        (self.root / "projects/demo").mkdir(parents=True)
        (self.root / "projects/demo/project.conf").write_text('PROJECT="demo"\n')
        self.references = self.root / "projects/demo/docs/game_reference"
        self.manual = self.references / "manuals/manual.txt"
        self.manual.parent.mkdir(parents=True)
        self.manual.write_text("User-supplied manual text.\n")
        self.log = Path(self.temp.name) / "tmux.jsonl"
        self.stub = Path(self.temp.name) / "tmux-stub"
        self.stub.write_text(
            f"#!{sys.executable}\n"
            "import json, os, sys\n"
            f"with open({str(self.log)!r}, 'a') as f: f.write(json.dumps(sys.argv[1:]) + '\\n')\n"
            "cmd = sys.argv[1]\n"
            "if cmd == os.environ.get('TMUX_FAIL_COMMAND'):\n"
            "    print('simulated tmux failure', file=sys.stderr); sys.exit(1)\n"
            "if cmd == 'list-sessions': print(os.environ.get('TMUX_SESSIONS', ''))\n"
            "elif cmd == 'new-session': print('$1\\t@10\\t%20')\n"
            "elif cmd == 'new-window': print('@11\\t%22')\n"
            "elif cmd == 'split-window': print('%21' if '-h' in sys.argv else '%23')\n"
            "elif cmd == 'display-message': print('0')\n"
        )
        self.stub.chmod(0o755)
        self.agent_log = Path(self.temp.name) / "agent.json"
        self.agent = Path(self.temp.name) / "agent with spaces"
        self.agent.write_text(
            f"#!{sys.executable}\nimport json, sys\n"
            f"with open({str(self.agent_log)!r}, 'w') as f: json.dump(sys.argv[1:], f)\n"
        )
        self.agent.chmod(0o755)
        self.env = patch.dict(os.environ, {
            "AGENT_REVIEW_TMUX_BIN": str(self.stub), "TMUX_SESSIONS": "", "TMUX_FAIL_COMMAND": "",
        })
        self.env.start()
        self.addCleanup(self.env.stop)
        self.args = argparse.Namespace(
            repo=self.root, project="demo", session="review-test",
            implementer_cmd=shlex.quote(str(self.agent)),
            reviewer_cmd=shlex.quote(str(self.agent)), task="Continue demo passes.", no_attach=True, check=False,
            implementer_model=None, implementer_effort=None, reviewer_model=None, reviewer_effort=None,
            permissions="inherit",
        )

    def launch(self):
        with contextlib.redirect_stdout(io.StringIO()):
            return launcher.launch(self.args)

    def permission_agents(self):
        self.args.permissions = "pass-cycle"
        self.args.reviewer_model = "chosen-reviewer"
        self.args.reviewer_effort = "high"
        for role, name in (("implementer", "codex"), ("reviewer", "claude")):
            binary = Path(self.temp.name) / name
            binary.write_bytes(self.agent.read_bytes())
            binary.chmod(0o755)
            setattr(self.args, f"{role}_cmd", shlex.quote(str(binary)))

    def smoke_spec(self):
        self.permission_agents()
        source = self.root / "projects/demo/source.asm"
        source.write_text("Entry:\n  JSR Helper\nHelper:\n  RTS\n")
        trace = self.root / "projects/demo/tools/trace/run_probe.py"
        trace.parent.mkdir(parents=True)
        trace.write_text("raise SystemExit(0)\n")
        spec = {"inspection": {"path": "projects/demo/source.asm", "symbols": ["Entry", "Helper"]},
                "trace": {"driver": "run_probe.py", "arguments": ["--scenario", "demo"]}}
        path = self.root / "smoke.json"
        path.write_text(json.dumps(spec))
        self.args.smoke_only = path
        return spec

    def test_smoke_only_delivers_both_probes_but_never_starts_watchers_or_changes_state(self):
        spec = self.smoke_spec()
        self.state(status="APPROVED")
        before = review.state_path(self.root).read_bytes()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        config = json.loads(self.config().read_text())
        self.assertEqual(config["smoke"], spec)
        self.assertNotIn("project-next-pass", self.config().with_name("task.md").read_text())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
        for role in ("reviewer", "implementer"):
            result, execute = self.run_worker(role=role)
            self.assertEqual(result, 0)
            execute.assert_not_called()
        self.assertEqual(sum(c[0] == "paste-buffer" for c in self.calls()), 2)
        self.assertFalse(self.config().with_name("ready").exists())
        self.assertEqual(review.state_path(self.root).read_bytes(), before)
        self.assertFalse((self.root / ".agents/reference_intake").exists())

    def test_reviewer_smoke_delivers_analysis_and_capture_only_to_reviewer(self):
        spec = self.smoke_spec()
        (self.root / "projects/demo/tools/trace/analyze_probe.py").write_text("raise SystemExit(0)\n")
        spec.update(trace_role="reviewer", analysis={"driver": "analyze_probe.py", "arguments": ["capture"]})
        self.args.smoke_only.write_text(json.dumps(spec))
        self.state(status="READY_FOR_REVIEW")
        before = review.state_path(self.root).read_bytes()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        for role in ("implementer", "reviewer"):
            text = self.config().with_name(f"smoke-{role}.md").read_text()
            self.assertEqual(" trace-project demo " in text, role == "reviewer")
            self.assertEqual(" analyze-project demo " in text, role == "reviewer")
            result, execute = self.run_worker(role=role)
            self.assertEqual(result, 0)
            execute.assert_not_called()
        self.assertEqual(review.state_path(self.root).read_bytes(), before)
        self.assertFalse(self.config().with_name("ready").exists())

    def test_normal_launch_refuses_a_leftover_smoke_session_without_changes(self):
        self.smoke_spec()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        self.assertIn(["set-option", "-t", "$1", "@nesrev_review_smoke", "1"], self.calls())
        before = {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()}
        previous_calls = len(self.calls())
        self.args.smoke_only = None
        with patch.dict(os.environ, {"TMUX_SESSIONS": f"$1\treview-test\t{self.root}\tdemo\t1"}):
            with self.assertRaisesRegex(review.UserError, "smoke-only; stop it with tmux kill-session -t review-test"):
                self.launch()
        calls = self.calls()[previous_calls:]
        self.assertEqual([c[0] for c in calls], ["list-sessions"])
        self.assertIn("#{@nesrev_review_smoke}", calls[0][-1])
        self.assertEqual(before, {p.relative_to(self.root): p.read_bytes() for p in self.root.rglob("*") if p.is_file()})

    def test_smoke_only_refuses_reconnection_and_non_scoped_modes(self):
        self.smoke_spec()
        for mode in ("inherit", "bypass"):
            self.args.permissions = mode
            with self.assertRaisesRegex(review.UserError, "scoped pass-cycle"):
                self.launch()
        self.args.permissions = "pass-cycle"
        with patch.dict(os.environ, {"TMUX_SESSIONS": f"$1\told\t{self.root}\tdemo\t"}):
            with self.assertRaisesRegex(review.UserError, "fresh agents"):
                self.launch()
        self.assertFalse((self.root / ".agents").exists())

    def test_smoke_only_eof_or_dead_agent_never_delivers_probes(self):
        self.smoke_spec()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        with self.assertRaises(EOFError):
            self.run_worker(answer=EOFError)
        with patch.object(launcher, "require_live_agents", side_effect=review.UserError("dead")):
            with self.assertRaisesRegex(review.UserError, "dead"):
                self.run_worker()
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
        self.assertFalse(self.config().with_name("ready").exists())

    def test_pass_cycle_is_the_cli_default(self):
        with patch.object(sys, "argv", ["launcher", "--project", "demo"]), patch.object(launcher, "launch", return_value=0) as launch:
            launcher.main()
        self.assertEqual(launch.call_args.args[0].permissions, "pass-cycle")

    def test_kickoff_requires_an_unambiguous_no_candidate_section(self):
        prompt = launcher.kickoff(self.root, "demo", "Complete the authorized passes.")
        self.assertIn("write exactly `_None._` alone in the section, without an explanation", prompt)

    def test_cli_accepts_explicit_bypass(self):
        argv = ["launcher", "--project", "demo", "--permissions", "bypass"]
        with patch.object(sys, "argv", argv), patch.object(launcher, "launch", return_value=0) as launch:
            self.assertEqual(launcher.main(), 0)
        self.assertEqual(launch.call_args.args[0].permissions, "bypass")

    def test_bypass_reaches_both_agents_without_installing_or_changing_profiles(self):
        self.permission_agents()
        binaries = {}
        for name in ("codex", "claude", "agy"):
            binary = Path(self.temp.name) / name
            binary.write_bytes(self.agent.read_bytes())
            binary.chmod(0o755)
            binaries[name] = shlex.quote(str(binary))
        saved = self.root / ".agents/permissions/commands.md"
        saved.parent.mkdir(parents=True)
        saved.write_text("Existing guide for another project; preserve me.\n")
        rules = self.root / ".codex/rules/nesrev-pass-cycle.rules"
        rules.parent.mkdir(parents=True)
        rules.write_text("Existing rules; preserve me.\n")
        self.args.permissions = "bypass"
        self.args.implementer_model, self.args.implementer_effort = "first-model", "high"
        self.args.reviewer_model, self.args.reviewer_effort = "second-model", "medium"
        for implementer in ("codex", "claude", "agy"):
            for reviewer in ("codex", "claude", "agy"):
                with self.subTest(implementer=implementer, reviewer=reviewer):
                    self.log.write_text("")
                    old_configs = set((self.root / ".agents/logs").glob("*/workspace.json"))
                    self.args.implementer_cmd, self.args.reviewer_cmd = binaries[implementer], binaries[reviewer]
                    with patch("builtins.input", side_effect=AssertionError("bypass must not request profile consent")), \
                         patch.object(launcher.permissions, "build_plan", side_effect=AssertionError("bypass must not manage profiles")):
                        self.launch()
                    config_path, = set((self.root / ".agents/logs").glob("*/workspace.json")) - old_configs
                    config = json.loads(config_path.read_text())
                    self.assertEqual(config["permission_mode"], "bypass")
                    commands = [c[-1] for c in self.calls() if c[0] == "respawn-pane"]
                    self.assertEqual(len(commands), 2)
                    for role, agent, command, model, effort in zip(
                        launcher.ROLES, (implementer, reviewer), commands,
                        ("first-model", "second-model"), ("high", "medium"),
                    ):
                        subprocess.run(["/bin/sh", "-c", command], cwd=self.root, check=True)
                        actual = json.loads(self.agent_log.read_text())
                        expected_effort = ["--config", f'model_reasoning_effort="{effort}"'] if agent == "codex" else ["--effort", effort]
                        flag = "--dangerously-bypass-approvals-and-sandbox" if agent == "codex" else "--dangerously-skip-permissions"
                        prompt_flag = ["--prompt-interactive"] if agent == "agy" else []
                        self.assertEqual(actual[:-1], ["--model", model, *expected_effort, flag, *prompt_flag])
                        self.assertEqual(config["commands"][role][1:], ["--model", model, *expected_effort, flag])
                        self.assertIn("not this run's permission setup", actual[-1])
                        self.assertIn("Reply READY and end your turn", actual[-1])
                    self.assertIn("not this run's permission setup", config_path.with_name("task.md").read_text())
                    self.assertFalse(config_path.with_name("ready").exists())
                    self.assertFalse(any(c[0] in {"send-keys", "load-buffer", "paste-buffer"} for c in self.calls()))
        self.assertEqual(saved.read_text(), "Existing guide for another project; preserve me.\n")
        self.assertEqual(rules.read_text(), "Existing rules; preserve me.\n")
        self.assertFalse((saved.parent / "receipt.json").exists())

    def test_bypass_fallback_preserves_agent_model_defaults(self):
        self.args.permissions = "bypass"
        self.args.implementer_cmd, self.args.reviewer_cmd = "codex", None
        with patch.object(launcher.shutil, "which", side_effect=lambda name: None if name == "claude" else "/agents/codex"):
            commands = launcher.launch_commands(self.args)
        self.assertEqual(commands, {role: ["/agents/codex", "--dangerously-bypass-approvals-and-sandbox"] for role in launcher.ROLES})

    def test_bypass_rejects_unknown_agents_before_creating_project_or_workspace(self):
        self.args.permissions, self.args.project = "bypass", "new_project"
        with self.assertRaisesRegex(review.UserError, "bypass permissions require codex, claude, or agy"):
            self.launch()
        self.assertFalse((self.root / "projects/new_project").exists())
        self.assertFalse((self.root / ".agents").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_bypass_rejects_competing_native_permission_options_before_launch(self):
        self.permission_agents()
        self.args.permissions = "bypass"
        self.args.reviewer_model = self.args.reviewer_effort = None
        codex, claude = self.args.implementer_cmd, self.args.reviewer_cmd
        for agent, options in (
            (codex, "--sandbox read-only"), (codex, "--ask-for-approval on-request"),
            (codex, '-c approval_policy="on-request"'), (codex, "-- --sandbox read-only"),
            (claude, "--permission-mode default"), (claude, "--settings another-profile.json"),
        ):
            with self.subTest(options=options):
                self.args.reviewer_cmd = agent + " " + options
                with self.assertRaisesRegex(review.UserError, "bypass permissions accept only"):
                    self.launch()
        self.assertFalse((self.root / ".agents").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_bypass_check_previews_native_commands_without_creating_or_prompting(self):
        self.permission_agents()
        self.args.permissions, self.args.check = "bypass", True
        self.scaffold_tools()
        for key, value in (("user.name", "Test"), ("user.email", "test@example.invalid")):
            subprocess.run(["git", "config", key, value], cwd=self.root, check=True)
        output = io.StringIO()
        with patch("builtins.input", side_effect=AssertionError("check must not prompt")), \
             patch.object(launcher.permissions, "build_plan", side_effect=AssertionError("bypass must not manage profiles")), \
             contextlib.redirect_stdout(output):
            self.assertEqual(launcher.launch(self.args), 0)
        for flag in ("--dangerously-bypass-approvals-and-sandbox", "--dangerously-skip-permissions"):
            self.assertIn(flag, output.getvalue())
        self.assertFalse((self.root / ".agents").exists())
        self.assertFalse((self.root / ".codex").exists())
        self.assertEqual(self.calls(), [])

    def test_bypass_reconnect_preserves_running_permission_mode(self):
        self.args.permissions = "bypass"
        with patch.dict(os.environ, {"TMUX_SESSIONS": f"$5\treview-test\t{self.root}\tdemo\t"}), \
             patch.object(launcher, "launch_commands", side_effect=AssertionError("reconnect must not change commands")), \
             contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(launcher.launch(self.args), 0)
        self.assertIn("permissions", output.getvalue())
        self.assertIn("require a restart", output.getvalue())
        self.assertFalse((self.root / ".agents").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_bypass_does_not_waive_missing_manual_or_startup_confirmation(self):
        self.permission_agents()
        self.args.permissions = "bypass"
        self.manual.unlink()
        self.launch()
        output = io.StringIO()
        with self.assertRaises(EOFError):
            self.run_worker(answer=["", EOFError], output=output)
        self.assertIn("NEEDS INPUT", output.getvalue())
        self.assertFalse(self.config().with_name("ready").exists())
        self.assertFalse((self.root / ".agents/reference_intake/demo.json").exists())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_permission_confirmation_happens_before_agents_start(self):
        self.permission_agents()
        def consent(_):
            self.assertFalse(any(c[0] == "new-session" for c in self.calls()))
            return "yes"
        with patch("builtins.input", side_effect=consent):
            self.launch()
        calls = [c[-1] for c in self.calls() if c[0] == "respawn-pane"]
        self.assertIn("--sandbox workspace-write --ask-for-approval on-request", calls[0])
        self.assertIn("--permission-mode default --setting-sources project --settings", calls[1])
        command = shlex.split(calls[1])[1:]
        self.assertEqual(command[command.index("--setting-sources") + 1], "project")
        workspace = json.loads(self.config().read_text())
        receipt = json.loads((self.root / ".agents/permissions/receipt.json").read_text())
        self.assertEqual(workspace["launch_configuration"], receipt["launch_configuration"])
        self.assertEqual(json.loads(self.agent_log.read_text()),
                         receipt["commands"]["implementer"][1:] + ["features", "list"])
        self.assertIn("--repo", self.config().with_name("task.md").read_text())
        self.assertTrue((self.root / ".codex/rules/nesrev-pass-cycle.rules").is_file())

    def test_reviewer_inspection_is_delivered_by_default_without_an_operator_reminder(self):
        self.permission_agents()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        implementer, reviewer = [shlex.split(c[-1])[-1] for c in self.calls() if c[0] == "respawn-pane"]
        self.assertNotIn("review-git demo", implementer)
        guide = (self.root / ".agents/permissions/commands.md").read_text()
        for command in ("review-search", "review-rom", "review-analogue"):
            self.assertNotIn(command, implementer)
        turns = [review.render_prompt(self.root, dict(project="demo", run_id="demo-pass", round=n,
                    max_rounds=3, status=status, review_base="base", review_head="head"), "reviewer")
                 for n, status in enumerate(("READY_FOR_REVIEW", "READY_FOR_REREVIEW"), 1)]
        for prompt in (reviewer, guide, *turns):
            self.assertIn(review.script_command(self.root) + " review-search demo", prompt)
            self.assertIn(review.script_command(self.root) + " review-search demo "
                          "projects/demo/docs/reverse_engineering/inventory/deferrals.csv ',closed$'", prompt)
            self.assertIn("playbook index", prompt)
            self.assertIn(review.script_command(self.root) + " review-rom demo", prompt)
            self.assertIn(review.script_command(self.root) + " review-analogue demo search 'PATTERN'", prompt)
            self.assertIn(review.script_command(self.root) + " review-analogue demo compare OFFSET LENGTH", prompt)
            self.assertIn("Check truncated", prompt)
            self.assertNotIn("use available rg or grep", prompt)
            self.assertIn("Read with offset and limit", prompt)
            self.assertIn("disjoint ranges", prompt)
            self.assertIn("several literal symbols", prompt)
            self.assertIn(review.script_command(self.root) + " find-project-symbols demo", prompt)
            self.assertIn(review.script_command(self.root) + " review-git demo diff", prompt)
            self.assertIn("Each command can take one file under `projects/demo/`", prompt)
            self.assertIn("ignore the index and use the packet and committed range", prompt)
            self.assertIn("ask the owner and wait", prompt)
            self.assertIn("Never skip a check", prompt)

    def test_managed_claude_requires_model_and_effort_before_startup(self):
        self.permission_agents()
        for field in ("reviewer_model", "reviewer_effort"):
            saved = getattr(self.args, field)
            setattr(self.args, field, None)
            with self.subTest(field=field), self.assertRaisesRegex(review.UserError, "exactly one explicit"):
                self.launch()
            setattr(self.args, field, saved)
        self.assertFalse((self.root / ".agents").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_request_hook_from_actual_launch_records_no_arguments_or_decisions(self):
        self.permission_agents()
        with patch("builtins.input", return_value="yes"):
            self.launch()
        workspace = json.loads(self.config().read_text())
        first, second = [c for c in self.calls() if c[0] == "respawn-pane"]
        self.assertNotIn("-e", first)
        self.assertEqual(workspace["request_log"]["roles"], ["reviewer"])
        name, run = second[second.index("-e") + 1].split("=", 1)
        self.assertEqual(run, self.config().parent.name)
        args = shlex.split(second[-1])
        settings = json.loads(Path(args[args.index("--settings") + 1]).read_text())
        self.assertEqual(set(settings["hooks"]), {"SessionStart", "PermissionRequest"})
        log = self.config().parent / workspace["request_log"]["file"]
        self.assertFalse(log.exists())
        for event, tool in (("SessionStart", ""), ("PermissionRequest", "Bash"),
                            ("PermissionRequest", "mcp__private-server__private-tool")):
            hook, = settings["hooks"][event][0]["hooks"]
            self.assertEqual(hook["type"], "command")
            payload = {"hook_event_name": event, "tool_name": tool, "tool_input": {"command": "secret"},
                       "session_id": "private-id", "transcript_path": "/private-path"}
            result = subprocess.run(["/bin/sh", "-c", hook["command"]], cwd=self.root.parent,
                                    env={name: run}, input=json.dumps(payload), text=True,
                                    capture_output=True, timeout=hook["timeout"])
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "", ""))
        rows = [json.loads(line) for line in log.read_text().splitlines()]
        for row in rows:
            self.assertRegex(row.pop("utc"), r"^\d{4}-.*\+00:00$")
        self.assertEqual(rows, [
            {"event": "SessionStart", "role": "reviewer"},
            {"event": "PermissionRequest", "role": "reviewer", "tool": "Bash"},
            {"event": "PermissionRequest", "role": "reviewer", "tool": "other"},
        ])
        self.assertEqual(log.stat().st_mode & 0o777, 0o600)

    def test_request_logs_cannot_redirect_the_workspace_outside_the_checkout(self):
        self.permission_agents()
        (self.root / ".agents").mkdir()
        (self.root / ".agents/logs").symlink_to(self.root.parent)
        with patch("builtins.input", side_effect=AssertionError("unexpected consent")), \
             self.assertRaisesRegex(review.UserError, "logs.*symlinks"):
            self.launch()
        self.assertFalse((self.root / ".agents/permissions").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_inherit_keeps_sources_and_records_mode_without_installing(self):
        self.permission_agents()
        self.args.permissions = "inherit"
        self.args.reviewer_model = self.args.reviewer_effort = None
        self.launch()
        workspace = json.loads(self.config().read_text())
        command = workspace["commands"]["reviewer"]
        self.assertNotIn("--setting-sources", command)
        self.assertNotIn("--permission-mode", command)
        self.assertNotIn("--settings", command)
        record = workspace["launch_configuration"]["reviewer"]
        self.assertEqual(record["profile"], "inherit")
        self.assertEqual(record["model_arguments"], [])
        self.assertIsNone(record["observed_setting_sources"])
        self.assertFalse((self.root / ".agents/permissions/receipt.json").exists())

    def test_dontask_is_explicit_and_only_applies_to_managed_claude(self):
        self.permission_agents()
        self.args.claude_permission_mode = "dontAsk"
        with patch("builtins.input", return_value="yes"):
            self.launch()
        workspace = json.loads(self.config().read_text())
        self.assertEqual(workspace["launch_configuration"]["reviewer"]["permission_mode_arguments"], ["dontAsk"])
        self.assertNotIn("request_log", workspace)
        self.assertNotIn("hooks", json.loads((self.root / ".agents/permissions/reviewer.json").read_text()))
        self.assertNotIn("dontAsk", workspace["commands"]["implementer"])
        for mode in ("inherit", "bypass"):
            self.args.permissions = mode
            with self.subTest(mode=mode), self.assertRaisesRegex(review.UserError, "requires --permissions pass-cycle"):
                launcher.launch_commands(self.args)

    def test_declined_permissions_do_not_start_agents_or_watchers(self):
        self.permission_agents()
        with patch("builtins.input", return_value="no"), self.assertRaisesRegex(review.UserError, "declined"):
            self.launch()
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))
        self.assertFalse((self.root / ".agents").exists())

    def test_bad_codex_config_stops_check_and_launch_before_consent(self):
        self.permission_agents()
        self.scaffold_tools()
        for key, value in (("user.name", "Test"), ("user.email", "test@example.invalid")):
            subprocess.run(["git", "config", key, value], cwd=self.root, check=True)
        self.args.reviewer_cmd = self.args.implementer_cmd
        codex = Path(shlex.split(self.args.reviewer_cmd)[0])
        codex.write_text(
            f"#!{sys.executable}\nimport os, sys\n"
            "assert sys.argv[-2:] == ['features', 'list']\n"
            "assert os.path.samefile(os.getcwd(), os.environ['CODEX_HOME'])\n"
            "assert os.environ['HOME'] == os.environ['CODEX_HOME']\n"
            "assert 'AGENT_REVIEW_TMUX_BIN' not in os.environ\n"
            "if 'chosen-reviewer' in sys.argv:\n"
            "    sys.exit('unknown setting')\n"
        )
        for check in (True, False):
            self.args.check = check
            with self.subTest(check=check), patch("builtins.input", side_effect=AssertionError("unexpected prompt")), \
                 self.assertRaisesRegex(review.UserError, "reviewer Codex configuration rejected.*unknown setting"):
                self.launch()
        self.assertFalse((self.root / "scaffold.log").exists())
        self.assertFalse((self.root / ".agents").exists())
        self.assertFalse((self.root / ".codex").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_check_previews_permissions_without_consent_or_installation(self):
        self.permission_agents()
        self.scaffold_tools()
        for key, value in (("user.name", "Test"), ("user.email", "test@example.invalid")):
            subprocess.run(["git", "config", key, value], cwd=self.root, check=True)
        self.args.check = True
        with patch("builtins.input", side_effect=AssertionError("check must not prompt")):
            self.launch()
        self.assertEqual(json.loads(self.agent_log.read_text())[-2:], ["features", "list"])
        self.assertFalse((self.root / ".agents").exists())
        self.assertFalse((self.root / ".codex").exists())

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()] if self.log.exists() else []

    def config(self):
        return next((self.root / ".agents/logs").glob("tmux-*/workspace.json"))

    def scaffold_tools(self, doctor_fails=False):
        self.root.joinpath("Makefile").write_text(
            "project-doctor:\n\t@echo doctor >> scaffold.log\n"
            + ("\t@exit 1\n" if doctor_fails else "")
            + "project-init:\n\t@echo init >> scaffold.log\n\t@bash "
            + shlex.quote(str(REPO / "scripts/new_project.sh"))
            + ' "$(PROJECT)" > scaffold.out\n'
        )

    def state(self, project="demo", status="READY_FOR_REVIEW"):
        state = {
            "project": project, "status": status, "run_id": "demo-pass-1", "round": 1,
            "review_head": "deadbeef", "prompts": {"reviewer": ".agents/prompt.md"},
        }
        review.write_state(self.root, state)
        (self.root / ".agents/prompt.md").write_text("Review the committed pass.\n")
        return state

    def test_creates_two_agents_and_two_watchers_without_pasting_before_confirmation(self):
        self.assertEqual(self.launch(), 0)
        calls = self.calls()
        self.assertEqual(sum(c[0] == "respawn-pane" for c in calls), 2)
        self.assertEqual(sum(c[0] == "split-window" for c in calls), 2)
        self.assertFalse(any(c[0] in {"send-keys", "load-buffer", "paste-buffer"} for c in calls))
        config = json.loads(self.config().read_text())
        self.assertEqual(config["panes"], {"implementer": "%20", "reviewer": "%21"})
        self.assertEqual(config["root"], str(self.root))
        self.assertIn("never push the projects branch", self.config().with_name("task.md").read_text())
        self.assertFalse(self.config().with_name("ready").exists())

    def test_agent_arguments_and_prompt_survive_shell_without_expansion(self):
        marker = Path(self.temp.name) / "must-not-exist"
        literal = f"$(touch {shlex.quote(str(marker))}) `touch {shlex.quote(str(marker))}` $HOME ; newline\n'quoted'"
        self.args.implementer_cmd += " " + shlex.quote(literal)
        self.launch()
        command = next(c[-1] for c in self.calls() if c[0] == "respawn-pane")
        subprocess.run(["/bin/sh", "-c", command], check=True, cwd=self.root)
        args = json.loads(self.agent_log.read_text())
        self.assertEqual(args[0], literal)
        self.assertIn("You are the implementer", args[1])
        self.assertIn(str(self.root), args[1])
        self.assertFalse(marker.exists())

    def test_missing_executable_fails_before_creating_any_tmux_resources(self):
        self.args.reviewer_cmd = "/nonexistent/agent"
        with self.assertRaisesRegex(review.UserError, "agent executable not found"):
            self.launch()
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_incomplete_existing_directory_is_not_overwritten(self):
        self.args.project = "partial"
        directory = self.root / "projects/partial"
        directory.mkdir()
        sentinel = directory / "notes.txt"
        sentinel.write_text("user work")
        with self.assertRaisesRegex(review.UserError, "has no project.conf"):
            self.launch()
        self.assertEqual(sentinel.read_text(), "user work")
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_new_project_uses_canonical_scaffold_and_routes_intake_before_passes(self):
        self.scaffold_tools()
        self.args.project = "new_game"
        self.launch()
        project = self.root / "projects/new_game"
        self.assertTrue((project / "project.conf").is_file())
        self.assertTrue((project / "reference").is_dir())
        self.assertFalse((project / "reference/new_game.nes").exists())
        self.assertEqual((self.root / "scaffold.log").read_text().splitlines(), ["doctor", "init"])
        task = self.config().with_name("task.md").read_text()
        self.assertIn("NEW_PROJECT.md", task)
        self.assertIn("--pass-id 0", task)
        self.assertIn("two required commits", task)
        self.assertIn("resume its pass cycle", task)

    def test_missing_toolchain_does_not_create_project_or_agents(self):
        self.scaffold_tools(doctor_fails=True)
        self.args.project = "new_game"
        with self.assertRaises(subprocess.CalledProcessError):
            self.launch()
        self.assertFalse((self.root / "projects/new_game").exists())
        self.assertEqual((self.root / "scaffold.log").read_text().splitlines(), ["doctor"])
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_setup_check_does_not_create_project_or_agents(self):
        self.scaffold_tools()
        subprocess.run(["git", "config", "user.name", "Test"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        self.args.project = "new_game"
        self.args.check = True
        self.assertEqual(self.launch(), 0)
        self.assertFalse((self.root / "projects/new_game").exists())
        self.assertFalse((self.root / ".agents").exists())
        self.assertEqual((self.root / "scaffold.log").read_text().splitlines(), ["doctor"])
        self.assertEqual(self.calls(), [])

    def test_setup_check_reports_missing_toolchain_without_launching(self):
        self.scaffold_tools(doctor_fails=True)
        self.args.check = True
        with self.assertRaises(subprocess.CalledProcessError):
            self.launch()
        self.assertFalse((self.root / ".agents").exists())

    def test_setup_check_rejects_missing_tools_for_supplied_pdf_without_launching(self):
        self.scaffold_tools()
        self.args.check = True
        self.manual.with_suffix(".pdf").write_text("PDF fixture")
        with patch.object(refs, "tool_status", return_value=(False, "install reference tool")):
            with self.assertRaisesRegex(review.UserError, "reference extraction tools"):
                self.launch()
        self.assertFalse((self.root / ".agents").exists())
        self.assertEqual(self.calls(), [])
        self.assertEqual(self.calls(), [])

    def test_default_reviewer_falls_back_to_codex_when_claude_is_absent(self):
        self.args.reviewer_cmd = None
        which = launcher.shutil.which
        def installed(value):
            return None if value == "claude" else str(self.agent) if value == "codex" else which(value)
        with patch.object(launcher.shutil, "which", side_effect=installed):
            self.launch()
        commands = [c[-1] for c in self.calls() if c[0] == "respawn-pane"]
        self.assertEqual(len(commands), 2)
        for command in commands:
            self.assertEqual(shlex.split(command)[1], str(self.agent))
        self.assertIn("You are the reviewer", commands[1])

    def test_default_reviewer_prefers_installed_claude(self):
        self.args.reviewer_cmd = None
        which = launcher.shutil.which
        def installed(value):
            if value == "claude":
                return str(self.agent)
            if value == "codex":
                raise AssertionError("should use installed Claude")
            return which(value)
        with patch.object(launcher.shutil, "which", side_effect=installed):
            self.launch()
        command = [c[-1] for c in self.calls() if c[0] == "respawn-pane"][1]
        self.assertEqual(shlex.split(command)[1], str(self.agent))

    def test_explicit_missing_reviewer_does_not_silently_fallback(self):
        self.args.reviewer_cmd = "/missing/chosen-reviewer"
        with self.assertRaisesRegex(review.UserError, "agent executable not found"):
            self.launch()
        self.assertFalse(any(c[0] == "new-session" for c in self.calls()))

    def test_claude_implementer_and_codex_reviewer_receive_their_own_roles(self):
        self.args.implementer_cmd = "claude --model chosen-implementer"
        self.args.reviewer_cmd = "codex --model chosen-reviewer"
        which = launcher.shutil.which
        def installed(value):
            return f"/agents/{value}" if value in ("claude", "codex", "agy") else which(value)
        with patch.object(launcher.shutil, "which", side_effect=installed):
            self.launch()
        commands = [shlex.split(c[-1]) for c in self.calls() if c[0] == "respawn-pane"]
        self.assertEqual(commands[0][1:4], ["/agents/claude", "--model", "chosen-implementer"])
        self.assertIn("You are the implementer", commands[0][4])
        self.assertEqual(commands[1][1:4], ["/agents/codex", "--model", "chosen-reviewer"])
        self.assertIn("You are the reviewer", commands[1][4])

    def test_cli_defaults_leave_models_and_effort_to_each_agent(self):
        with patch.object(sys, "argv", ["launcher", "--project", "demo"]), patch.object(launcher, "launch", return_value=0) as launch:
            self.assertEqual(launcher.main(), 0)
        args = launch.call_args.args[0]
        with patch.object(launcher.shutil, "which", side_effect=lambda name: f"/agents/{name}"):
            self.assertEqual(launcher.role_command(args, "implementer"), ["/agents/codex"])
            self.assertEqual(launcher.role_command(args, "reviewer"), ["/agents/claude"])
        for role in launcher.ROLES:
            self.assertIsNone(getattr(args, f"{role}_model"))
            self.assertIsNone(getattr(args, f"{role}_effort"))

    def test_cli_parses_independent_models_and_effort_including_alias(self):
        argv = ["launcher", "--project", "demo", "--implementer-model", "first-model",
                "--implementer-effort", "high", "--reviewer-model", "second-model",
                "--reviewer-reasoning-effort", "medium"]
        with patch.object(sys, "argv", argv), patch.object(launcher, "launch", return_value=0) as launch:
            self.assertEqual(launcher.main(), 0)
        args = launch.call_args.args[0]
        self.assertEqual((args.implementer_model, args.implementer_effort), ("first-model", "high"))
        self.assertEqual((args.reviewer_model, args.reviewer_effort), ("second-model", "medium"))

    def test_independent_models_and_effort_reach_each_tmux_agent(self):
        which = launcher.shutil.which
        def installed(value):
            return f"/agents/{value}" if value in ("claude", "codex", "agy") else which(value)
        self.args.implementer_model, self.args.implementer_effort = "first-model", "high"
        self.args.reviewer_model, self.args.reviewer_effort = "second-model", "medium"
        for implementer in ("codex", "claude", "agy"):
            for reviewer in ("codex", "claude", "agy"):
                with self.subTest(implementer=implementer, reviewer=reviewer):
                    self.log.write_text("")
                    self.args.implementer_cmd, self.args.reviewer_cmd = implementer, reviewer
                    with patch.object(launcher.shutil, "which", side_effect=installed):
                        self.launch()
                    commands = [shlex.split(c[-1]) for c in self.calls() if c[0] == "respawn-pane"]
                    self.assertEqual(len(commands), 2)
                    for command, role, agent, model, effort in zip(
                        commands, launcher.ROLES, (implementer, reviewer),
                        ("first-model", "second-model"), ("high", "medium"),
                    ):
                        expected = ["--config", f'model_reasoning_effort="{effort}"'] if agent == "codex" else ["--effort", effort]
                        prompt_flag = ["--prompt-interactive"] if agent == "agy" else []
                        self.assertEqual(command[:-1], ["exec", f"/agents/{agent}", "--model", model, *expected, *prompt_flag])
                        self.assertIn(f"You are the {role}", command[-1])

    def test_model_and_effort_can_be_selected_separately(self):
        for agent in ("codex", "claude", "agy"):
            self.args.implementer_cmd = agent
            with self.subTest(agent=agent), patch.object(launcher.shutil, "which", return_value=f"/agents/{agent}"):
                self.args.implementer_model, self.args.implementer_effort = "chosen-model", None
                self.assertEqual(launcher.role_command(self.args, "implementer"), [f"/agents/{agent}", "--model", "chosen-model"])
                self.args.implementer_model, self.args.implementer_effort = None, "high"
                expected = ["--config", 'model_reasoning_effort="high"'] if agent == "codex" else ["--effort", "high"]
                self.assertEqual(launcher.role_command(self.args, "implementer"), [f"/agents/{agent}", *expected])
                self.assertEqual(launcher.role_command(self.args, "reviewer"), [f"/agents/{agent}"])

    def test_codex_fallback_uses_codex_effort_option(self):
        self.args.reviewer_cmd = None
        self.args.reviewer_model, self.args.reviewer_effort = "chosen-model", "high"
        with patch.object(launcher.shutil, "which", side_effect=lambda name: None if name == "claude" else "/agents/codex"):
            self.assertEqual(launcher.role_command(self.args, "reviewer"),
                             ["/agents/codex", "--model", "chosen-model", "--config", 'model_reasoning_effort="high"'])

    def test_model_option_survives_shell_transport_without_expansion(self):
        marker = Path(self.temp.name) / "must-not-exist"
        model = f"chosen 'model' $(touch {shlex.quote(str(marker))}) `touch {shlex.quote(str(marker))}` $HOME"
        for agent in ("codex", "claude", "agy"):
            with self.subTest(agent=agent):
                executable = Path(self.temp.name) / agent
                executable.symlink_to(self.agent)
                self.args.implementer_cmd = shlex.quote(str(executable))
                self.args.implementer_model, self.args.implementer_effort = model, "high"
                self.log.write_text("")
                self.launch()
                command = next(c[-1] for c in self.calls() if c[0] == "respawn-pane")
                subprocess.run(["/bin/sh", "-c", command], check=True, cwd=self.root)
                actual = json.loads(self.agent_log.read_text())
                self.assertEqual(actual[:2], ["--model", model])
                self.assertEqual(actual[2:4], ["--config", 'model_reasoning_effort="high"'] if agent == "codex" else ["--effort", "high"])
                if agent == "agy":
                    self.assertEqual(actual[4], "--prompt-interactive")
                self.assertIn("You are the implementer", actual[-1])
                self.assertFalse(marker.exists())

    def test_custom_wrapper_overrides_fail_before_scaffolding_or_launch(self):
        self.args.project = "new_project"
        self.args.reviewer_effort = "high"
        with self.assertRaisesRegex(review.UserError, "custom wrapper"):
            self.launch()
        self.assertFalse((self.root / "projects/new_project").exists())
        self.assertFalse((self.root / ".agents").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_duplicate_native_settings_and_invalid_values_are_rejected(self):
        for command, setting in (
            ("codex --model native", "model"), ("codex -mnative", "model"),
            ("claude --model=native", "model"), ("claude --effort high", "effort"),
            ("claude --effort=high", "effort"),
            ("agy --model=native", "model"), ("agy --effort high", "effort"),
            ("agy --effort=high", "effort"),
            ("agy -model=native", "model"), ("agy -effort high", "effort"),
            ('codex -c model="native"', "model"),
            ('codex -cmodel_reasoning_effort="high"', "effort"),
            ('codex --config=model_reasoning_effort="high"', "effort"),
        ):
            with self.subTest(command=command), patch.object(launcher.shutil, "which", return_value="/agents/cli"):
                self.args.reviewer_cmd = command
                self.args.reviewer_model = "chosen" if setting == "model" else None
                self.args.reviewer_effort = "medium" if setting == "effort" else None
                with self.assertRaisesRegex(review.UserError, "not both"):
                    launcher.role_command(self.args, "reviewer")
        self.args.reviewer_cmd = "codex"
        self.args.reviewer_effort = None
        for value in ("", " ", "--other-option"):
            with self.subTest(value=value), patch.object(launcher.shutil, "which", return_value="/agents/codex"):
                self.args.reviewer_model = value
                with self.assertRaisesRegex(review.UserError, "nonempty value"):
                    launcher.role_command(self.args, "reviewer")
        self.args.reviewer_cmd, self.args.reviewer_model = "codex --", "chosen"
        with patch.object(launcher.shutil, "which", return_value="/agents/codex"):
            with self.assertRaisesRegex(review.UserError, "argument terminator"):
                launcher.role_command(self.args, "reviewer")

    def test_setup_check_prints_model_and_effort_choices_without_launching(self):
        self.scaffold_tools()
        subprocess.run(["git", "config", "user.name", "Test"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        self.args.check = True
        self.args.implementer_cmd, self.args.reviewer_cmd = "codex", "claude"
        self.args.implementer_model, self.args.implementer_effort = "first-model", "high"
        self.args.reviewer_model, self.args.reviewer_effort = "second-model", "medium"
        which = launcher.shutil.which
        output = io.StringIO()
        with patch.object(launcher.shutil, "which", side_effect=lambda name: f"/agents/{name}" if name in ("codex", "claude", "agy") else which(name)), contextlib.redirect_stdout(output):
            self.assertEqual(launcher.launch(self.args), 0)
        self.assertIn('implementer: /agents/codex --model first-model --config', output.getvalue())
        self.assertIn('model_reasoning_effort="high"', output.getvalue())
        self.assertIn('reviewer: /agents/claude --model second-model --effort medium', output.getvalue())
        self.assertEqual(self.calls(), [])
        self.assertFalse((self.root / ".agents").exists())

    def test_existing_project_is_not_rescaffolded(self):
        config = self.root / "projects/demo/project.conf"
        original = config.read_bytes()
        self.launch()
        self.assertIn(["set-option", "-t", "$1", "@nesrev_review_smoke", "0"], self.calls())
        self.assertEqual(config.read_bytes(), original)
        self.assertFalse((self.root / "scaffold.log").exists())

    def test_existing_session_and_other_session_for_same_checkout_are_preserved(self):
        for sessions in ("$5\treview-test\t/other/checkout\tdemo\t", f"$5\tanother-name\t{self.root}\tother\t"):
            with self.subTest(sessions=sessions), patch.dict(os.environ, {"TMUX_SESSIONS": sessions}):
                with self.assertRaisesRegex(review.UserError, "already exists"):
                    self.launch()
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_repeated_launch_reconnects_without_restarting_agents_or_wiping_state(self):
        self.state()
        before = review.state_path(self.root).read_bytes()
        self.args.no_attach = False
        self.args.reviewer_cmd = "/not/needed/when/reconnecting"
        self.args.implementer_model, self.args.reviewer_effort = "not-applied", "not-applied"
        with patch.dict(os.environ, {"TMUX": "live", "TMUX_SESSIONS": f"$5\texisting-name\t{self.root}\tdemo\t"}):
            self.launch()
        self.assertEqual([c[0] for c in self.calls()], ["list-sessions", "switch-client"])
        self.assertEqual(self.calls()[-1], ["switch-client", "-t", "$5"])
        self.assertEqual(review.state_path(self.root).read_bytes(), before)
        self.assertFalse((self.root / ".agents/logs").exists())

    def test_repeated_detached_launch_does_not_attach_or_create_agents(self):
        for marker in ("", "0"):
            with self.subTest(marker=marker), patch.dict(os.environ, {
                "TMUX_SESSIONS": f"$5\texisting-name\t{self.root}\tdemo\t{marker}",
            }):
                self.launch()
        self.assertEqual([c[0] for c in self.calls()], ["list-sessions", "list-sessions"])

    def test_setup_failure_removes_only_the_session_it_created(self):
        with patch.dict(os.environ, {"TMUX_FAIL_COMMAND": "new-window"}):
            with self.assertRaises(subprocess.CalledProcessError):
                self.launch()
        self.assertEqual(self.calls()[-1], ["kill-session", "-t", "$1"])

    def test_failed_session_creation_does_not_kill_an_existing_session(self):
        with patch.dict(os.environ, {"TMUX_FAIL_COMMAND": "new-session"}):
            with self.assertRaises(subprocess.CalledProcessError):
                self.launch()
        self.assertFalse(any(c[0] == "kill-session" for c in self.calls()))

    def test_unfinished_other_project_review_blocks_launch_without_changing_state(self):
        self.state(project="other")
        before = review.state_path(self.root).read_bytes()
        with self.assertRaisesRegex(review.UserError, "unfinished review for other"):
            self.launch()
        self.assertEqual(before, review.state_path(self.root).read_bytes())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_completed_other_project_review_is_preserved(self):
        self.state(project="other", status="APPROVED")
        before = review.state_path(self.root).read_bytes()
        self.launch()
        self.assertEqual(before, review.state_path(self.root).read_bytes())

    def test_inside_tmux_switches_client_instead_of_nesting_an_attachment(self):
        self.args.no_attach = False
        with patch.dict(os.environ, {"TMUX": "existing-session"}):
            self.launch()
        self.assertEqual(self.calls()[-1], ["switch-client", "-t", "$1"])

    def test_outside_tmux_attaches(self):
        self.args.no_attach = False
        with patch.dict(os.environ, {"TMUX": ""}):
            self.launch()
        self.assertEqual(self.calls()[-1], ["attach-session", "-t", "$1"])

    def run_worker(self, answer="", notify=None, role="implementer", output=None):
        previous = Path.cwd()
        self.addCleanup(os.chdir, previous)
        answers = [answer] if isinstance(answer, str) else answer
        with patch("builtins.input", side_effect=answers), \
             patch.object(launcher.os, "execve") as execute, \
             contextlib.redirect_stdout(output if output is not None else io.StringIO()):
            if notify is None:
                result = launcher.run_worker(self.config(), role)
            else:
                with patch.object(launcher.subprocess, "run", side_effect=notify):
                    result = launcher.run_worker(self.config(), role)
        return result, execute

    def test_startup_eof_does_not_arm_watchers_or_send_a_task(self):
        self.launch()
        with self.assertRaises(EOFError):
            self.run_worker(answer=EOFError)
        self.assertFalse(self.config().with_name("ready").exists())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_missing_manual_never_starts_on_enter_even_after_intake_approval(self):
        self.manual.unlink()
        self.manual.with_name(".gitkeep").write_text("placeholder")
        self.manual.with_name("empty.pdf").touch()
        hidden = self.manual.parent / ".cache"
        hidden.mkdir()
        (hidden / "manual.txt").write_text("not an input")
        (self.references / "faqs").mkdir()
        (self.references / "faqs/guide.txt").write_text("Optional guide is not a manual.")
        self.launch()
        for status in (None, "IMPLEMENTING", "READY_FOR_REVIEW", "CHANGES_REQUESTED", "APPROVED"):
            with self.subTest(status=status):
                if status:
                    self.state(status=status)
                before = review.state_path(self.root).read_bytes() if status else None
                output = io.StringIO()
                with self.assertRaises(EOFError):
                    self.run_worker(answer=["", "", EOFError], output=output)
                self.assertIn("NEEDS INPUT", output.getvalue())
                self.assertFalse(self.config().with_name("ready").exists())
                self.assertFalse((self.root / ".agents/reference_intake/demo.json").exists())
                self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
                if status:
                    self.assertEqual(review.state_path(self.root).read_bytes(), before)

    def test_user_can_supply_manual_and_optional_faq_while_startup_waits(self):
        self.manual.unlink()
        self.launch()
        prompts = []
        output = io.StringIO()
        def answer(prompt):
            prompts.append(prompt)
            self.assertFalse(self.config().with_name("ready").exists())
            self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
            self.assertIn(str(self.manual.parent), output.getvalue())
            self.assertIn(str(self.references / "faqs"), output.getvalue())
            if len(prompts) == 2:
                self.manual.write_text("Supplied after the first prompt.")
                (self.references / "faqs").mkdir()
                (self.references / "faqs/guide.txt").write_text("Optional FAQ.")
            self.assertLessEqual(len(prompts), 2)
            return ""
        self.run_worker(answer=answer, output=output)
        self.assertEqual(len(prompts), 2)
        record = json.loads((self.root / ".agents/reference_intake/demo.json").read_text())
        self.assertEqual(record["manual_decision"], "provided")
        self.assertEqual(record["manual_files"], ["projects/demo/docs/game_reference/manuals/manual.txt"])
        self.assertEqual(record["faq_files"], ["projects/demo/docs/game_reference/faqs/guide.txt"])
        self.assertTrue(self.config().with_name("ready").exists())

    def test_explicit_manual_waiver_warns_before_choice_and_persists_for_restart(self):
        self.manual.unlink()
        (self.references / "faqs").mkdir()
        (self.references / "faqs/guide.txt").write_text("Still process the FAQ after a manual waiver.")
        self.launch()
        output = io.StringIO()
        def waive(prompt):
            self.assertIn(launcher.MANUAL_WARNING, output.getvalue())
            self.assertIn("continue without a manual", prompt)
            return "continue without a manual"
        self.run_worker(answer=waive, output=output)
        record_path = self.root / ".agents/reference_intake/demo.json"
        record = json.loads(record_path.read_text())
        self.assertEqual(record["manual_decision"], "waived")
        self.assertEqual(record["warning"], launcher.MANUAL_WARNING)
        self.assertEqual(record["faq_files"], ["projects/demo/docs/game_reference/faqs/guide.txt"])
        self.assertTrue(self.config().with_name("ready").exists())
        with patch("builtins.input", side_effect=[""]) as answer, contextlib.redirect_stdout(output):
            launcher.confirm_references(self.root, "demo")
        answer.assert_called_once()
        self.assertIn("earlier explicit choice", output.getvalue())
        self.assertEqual(json.loads(record_path.read_text()), record)

    def test_ambiguous_answers_do_not_waive_a_missing_manual(self):
        self.manual.unlink()
        self.launch()
        with self.assertRaises(EOFError):
            self.run_worker(answer=["yes", "skip", "no references available", EOFError])
        self.assertFalse(self.config().with_name("ready").exists())
        self.assertFalse((self.root / ".agents/reference_intake/demo.json").exists())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_newly_supplied_manual_replaces_previous_waiver(self):
        record_path = self.root / ".agents/reference_intake/demo.json"
        review.atomic_write(record_path, json.dumps({"project": "demo", "manual_decision": "waived"}))
        with patch("builtins.input", return_value=""), contextlib.redirect_stdout(io.StringIO()):
            launcher.confirm_references(self.root, "demo")
        self.assertEqual(json.loads(record_path.read_text())["manual_decision"], "provided")
        self.manual.unlink()
        self.launch()
        with self.assertRaises(EOFError):
            self.run_worker(answer=["", EOFError])
        self.assertFalse(self.config().with_name("ready").exists())

    def test_missing_ocr_for_optional_faq_blocks_startup_and_pending_approval(self):
        (self.references / "faqs").mkdir()
        (self.references / "faqs/scan.pdf").write_text("PDF FAQ fixture")
        self.state(status="APPROVED")
        before = review.state_path(self.root).read_bytes()
        self.launch()
        output = io.StringIO()
        with patch.object(refs, "tool_status", return_value=(False, "install OCR tools")):
            with self.assertRaises(EOFError):
                self.run_worker(answer=["", EOFError], output=output)
        self.assertIn("NEEDS INPUT: reference extraction tools", output.getvalue())
        self.assertIn("Install or repair", output.getvalue())
        self.assertFalse(self.config().with_name("ready").exists())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
        self.assertEqual(review.state_path(self.root).read_bytes(), before)

    def test_fixing_ocr_tools_resumes_startup_without_repeating_manual_waiver(self):
        self.manual.unlink()
        (self.references / "faqs").mkdir()
        (self.references / "faqs/scan.png").write_text("Scanned FAQ fixture")
        self.launch()
        prompts = []
        repaired = False
        def answer(prompt):
            nonlocal repaired
            prompts.append(prompt)
            self.assertFalse(self.config().with_name("ready").exists())
            self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
            if len(prompts) == 1:
                return "continue without a manual"
            self.assertEqual(len(prompts), 2)
            repaired = True
            return ""
        with patch.object(refs, "tool_status", side_effect=lambda _: (repaired, "OCR tool fixture")):
            self.run_worker(answer=answer)
        self.assertTrue(self.config().with_name("ready").exists())
        self.assertTrue(any(c[0] == "paste-buffer" for c in self.calls()))
        record = json.loads((self.root / ".agents/reference_intake/demo.json").read_text())
        self.assertEqual(record["manual_decision"], "waived")
        self.assertEqual(record["faq_files"], ["projects/demo/docs/game_reference/faqs/scan.png"])

    def test_invalid_or_other_project_reference_record_cannot_waive_manual(self):
        self.manual.unlink()
        self.launch()
        record_path = self.root / ".agents/reference_intake/demo.json"
        for record in ([], {}, {"project": "other", "manual_decision": "waived"},
                       {"project": "demo", "manual_decision": "unknown"}):
            with self.subTest(record=record):
                review.atomic_write(record_path, json.dumps(record))
                with self.assertRaisesRegex(review.UserError, "invalid reference intake record"):
                    self.run_worker()
                self.assertFalse(self.config().with_name("ready").exists())
                self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_startup_confirmation_sends_task_and_executes_filtered_watcher(self):
        self.launch()
        result, execute = self.run_worker()
        self.assertEqual(result, 0)
        self.assertTrue(self.config().with_name("ready").exists())
        self.assertTrue(any(c[0] == "paste-buffer" for c in self.calls()))
        argv = execute.call_args.args[1]
        self.assertEqual(argv[argv.index("--project") + 1], "demo")
        self.assertEqual(argv[argv.index("--worker-id") + 1], self.config().parent.name)
        self.assertEqual(execute.call_args.args[2]["AGENT_REVIEW_TMUX_IMPLEMENTER"], "%20")
        ignored = subprocess.run(
            ["git", "-c", "core.excludesFile=/dev/null", "check-ignore", "-q", "--no-index",
             ".agents/reference_intake/demo.json"], cwd=self.root,
        )
        self.assertEqual(ignored.returncode, 0, "reference choice must stay ignored even in an older checkout")

    def test_pending_review_resumes_via_watcher_without_starting_another_pass(self):
        self.state()
        self.launch()
        self.run_worker()
        self.assertTrue(self.config().with_name("ready").exists())
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_both_roles_receive_task_scope_and_pass_limit(self):
        self.args.task = "Review one pass. Operator instruction: stop after pass 1."
        self.launch()
        task = self.config().with_name("task.md")
        self.assertIn(self.args.task, task.read_text())
        self.assertIn("Stop after archiving and committing the final authorized pass", task.read_text())
        self.assertIn("No command enforces a pass count", task.read_text())
        for role in launcher.ROLES:
            with self.subTest(role=role):
                prompt = launcher.bootstrap(role, "demo", self.root, task, "inherit")
                self.assertIn(f"Read {task}", prompt)
                if role == "reviewer":
                    self.assertIn("task scope and any operator-defined pass limit", prompt)
                    self.assertIn("implementation steps belong to the implementer", prompt)

    def test_bypass_restart_overrides_legacy_guidance_on_delivered_handoffs(self):
        self.permission_agents()
        self.args.permissions = "bypass"
        state = self.state(status="CHANGES_REQUESTED")
        guide = self.root / ".agents/permissions/commands.md"
        guide.parent.mkdir(parents=True)
        guide.write_text("stage-project other_project -- <path>\n")
        # Frozen pre-bypass guidance, including extra operator instructions that
        # must survive the restart rather than being lost by re-rendering.
        legacy = (
            "Run: demo-pass-1\nReview: .agents/review-01.md\n"
            "Fix or dispute each finding; use reready --generate-packet.\n"
            "If `.agents/permissions/commands.md` exists, follow its Git command forms.\n"
            "Operator instruction: stop after the agreed three passes.\n"
        )
        original = self.root / ".agents/legacy-prompt.md"
        original.write_text(legacy)
        state["prompts"] = {role: ".agents/legacy-prompt.md" for role in launcher.ROLES}
        review.write_state(self.root, state)
        self.launch()
        workers = {}
        for role in launcher.ROLES:
            _, execute = self.run_worker(role=role)
            argv = execute.call_args.args[1]
            workers[role] = (
                review.build_parser().parse_args([*argv[2:], "--once"]),
                execute.call_args.args[2],
            )
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))
        for status, role in (
            ("CHANGES_REQUESTED", "implementer"), ("APPROVED", "implementer"),
            ("REVIEW_ROUNDS_EXHAUSTED", "implementer"),
            ("READY_FOR_REVIEW", "reviewer"), ("READY_FOR_REREVIEW", "reviewer"),
        ):
            with self.subTest(status=status):
                state["status"] = status
                review.write_state(self.root, state)
                before = review.state_path(self.root).read_bytes()
                args, env = workers[role]
                with patch.object(review, "repo_root", return_value=self.root), patch.dict(os.environ, env):
                    self.assertEqual(review.command_watch(args), 0)
                    delivered_count = len(self.calls())
                    self.assertEqual(review.command_watch(args), 3)
                self.assertEqual(len(self.calls()), delivered_count, "restart must not duplicate a turn")
                loaded = [c for c in self.calls() if c[0] == "load-buffer"][-1]
                delivery = Path(loaded[-1])
                self.assertNotEqual(delivery, original)
                text = delivery.read_text()
                self.assertTrue(text.startswith(legacy + "\n\n"))
                suffix = text[len(legacy):]
                self.assertIn("supersede any saved permission-guide instructions above", suffix)
                self.assertIn("--permissions bypass", suffix)
                self.assertIn("not this run's permission setup", suffix)
                self.assertEqual(original.read_text(), legacy)
                self.assertEqual(guide.read_text(), "stage-project other_project -- <path>\n")
                self.assertEqual(review.state_path(self.root).read_bytes(), before)

    def test_bypass_missing_or_empty_delivery_context_does_not_mark_turn_seen(self):
        self.permission_agents()
        self.args.permissions = "bypass"
        state = self.state()
        self.launch()
        self.run_worker()
        _, execute = self.run_worker(role="reviewer")
        args = review.build_parser().parse_args([*execute.call_args.args[1][2:], "--once"])
        context = self.config().with_name("prompt-context.md")
        saved = context.read_text()
        for missing in (True, False):
            with self.subTest(missing=missing):
                if missing:
                    context.unlink()
                else:
                    context.write_text("  \n")
                with patch.object(review, "repo_root", return_value=self.root), \
                     patch.object(review, "run_notify") as notify:
                    with self.assertRaisesRegex(review.UserError, "prompt context"):
                        review.command_watch(args)
                notify.assert_not_called()
                self.assertFalse(list(review.run_dir(self.root, state).glob("workers/*.seen")))
        context.write_text(saved)
        with patch.object(review, "repo_root", return_value=self.root), patch.object(review, "run_notify"):
            self.assertEqual(review.command_watch(args), 0)

    def test_non_bypass_workers_keep_original_handoff_delivery(self):
        for mode in ("pass-cycle", "inherit"):
            with self.subTest(mode=mode):
                self.args.permissions = mode
                self.state()
                if mode == "pass-cycle":
                    self.permission_agents()
                old_configs = set((self.root / ".agents/logs").glob("*/workspace.json"))
                with patch("builtins.input", return_value="yes"):
                    self.launch()
                config, = set((self.root / ".agents/logs").glob("*/workspace.json")) - old_configs
                with patch.object(self, "config", return_value=config):
                    self.run_worker()
                    _, execute = self.run_worker(role="reviewer")
                self.assertNotIn("--prompt-context", execute.call_args.args[1])
                self.assertFalse(config.with_name("prompt-context.md").exists())

    def test_dead_agent_prevents_startup(self):
        self.launch()
        with patch.object(launcher, "tmux", return_value=subprocess.CompletedProcess([], 0, "1\n", "")):
            with self.assertRaisesRegex(review.UserError, "implementer exited"):
                self.run_worker()
        self.assertFalse(self.config().with_name("ready").exists())

    def test_failed_kickoff_does_not_arm_watchers(self):
        self.launch()
        with patch.dict(os.environ, {"TMUX_FAIL_COMMAND": "paste-buffer"}):
            with self.assertRaises(subprocess.CalledProcessError):
                self.run_worker()
        self.assertFalse(self.config().with_name("ready").exists())

    def test_reviewer_reports_dead_or_missing_startup_pane_without_arming(self):
        self.state()
        self.launch()
        before = review.state_path(self.root).read_bytes()
        for result in (subprocess.CompletedProcess([], 0, "1\n", ""),
                       subprocess.CompletedProcess([], 1, "", "pane not found")):
            with self.subTest(returncode=result.returncode), \
                 patch.object(launcher, "tmux", return_value=result) as transport, \
                 patch.object(launcher.time, "sleep", side_effect=AssertionError("reviewer kept waiting after startup died")), \
                 patch.object(launcher.os, "execve") as execute:
                with self.assertRaisesRegex(review.UserError, "startup watcher exited before confirmation completed"):
                    self.run_worker(role="reviewer")
                execute.assert_not_called()
                transport.assert_called_once_with("display-message", "-p", "-t", "%22", "#{pane_dead}", check=False)
                self.assertFalse(self.config().with_name("ready").exists())
                self.assertEqual(review.state_path(self.root).read_bytes(), before)

    def test_reviewer_waits_for_live_startup_then_runs_after_confirmation(self):
        self.launch()
        ready = self.config().with_name("ready")
        with patch.object(launcher.time, "sleep", side_effect=lambda _: ready.touch()) as wait:
            result, execute = self.run_worker(role="reviewer")
        self.assertEqual(result, 0)
        wait.assert_called_once_with(0.5)
        argv = execute.call_args.args[1]
        self.assertEqual(argv[argv.index("--role") + 1], "reviewer")
        self.assertFalse(any(c[0] == "paste-buffer" for c in self.calls()))

    def test_reviewer_handles_confirmation_arriving_during_liveness_check(self):
        self.launch()
        def finished(*args, **kwargs):
            self.config().with_name("ready").touch()
            return subprocess.CompletedProcess([], 0, "1\n", "")
        with patch.object(launcher, "tmux", side_effect=finished), patch.object(launcher.time, "sleep"):
            result, execute = self.run_worker(role="reviewer")
        self.assertEqual(result, 0)
        execute.assert_called_once()

    def test_worker_id_cannot_escape_notification_directory(self):
        args = argparse.Namespace(worker_id="../../escape", project="demo")
        with patch.object(review, "repo_root", return_value=self.root):
            with self.assertRaisesRegex(review.UserError, "worker id"):
                review.command_watch(args)

    def test_project_filter_does_not_deliver_another_projects_prompt(self):
        self.state(project="other")
        args = argparse.Namespace(
            role="reviewer", project="demo", worker_id="launch-1", once=True,
            timeout=None, interval=0, notify=None,
        )
        with patch.object(review, "repo_root", return_value=self.root), \
             patch.object(review, "run_notify") as notify, contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(review.command_watch(args), 3)
            notify.assert_not_called()
        self.assertFalse((self.root / ".agents/runs").exists())

    def test_new_workers_receive_pending_turn_once_despite_old_delivery_markers(self):
        state = self.state()
        args = argparse.Namespace(
            role="reviewer", project="demo", worker_id=None, once=True,
            timeout=None, interval=0, notify=None,
        )
        with patch.object(review, "repo_root", return_value=self.root), \
             patch.object(review, "run_notify") as notify, contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(review.command_watch(args), 0)
            args.worker_id = "launch-1"
            self.assertEqual(review.command_watch(args), 0)
            self.assertEqual(review.command_watch(args), 3)
            self.assertEqual(notify.call_count, 2)
        self.assertTrue((review.run_dir(self.root, state) / "workers/launch-1-reviewer.seen").exists())


    def test_agy_inherits_settings_and_uses_interactive_prompt_for_both_roles(self):
        binary = Path(self.temp.name) / "agy"
        binary.write_bytes(self.agent.read_bytes())
        binary.chmod(0o755)
        for role in launcher.ROLES:
            setattr(self.args, f"{role}_cmd", shlex.quote(str(binary)) + " --sandbox --mode accept-edits")
        self.launch()
        for role, call in zip(launcher.ROLES, [c for c in self.calls() if c[0] == "respawn-pane"]):
            subprocess.run(["/bin/sh", "-c", call[-1]], cwd=self.root, check=True)
            actual = json.loads(self.agent_log.read_text())
            self.assertEqual(actual[:-1], ["--sandbox", "--mode", "accept-edits", "--prompt-interactive"])
            self.assertIn(f"You are the {role}", actual[-1])
            self.assertIn("Reply READY and end your turn", actual[-1])
        self.assertFalse((self.root / ".agents/permissions").exists())

    def test_agy_pass_cycle_refuses_before_mutating_checkout_or_launching(self):
        binary = Path(self.temp.name) / "agy"
        binary.write_bytes(self.agent.read_bytes())
        binary.chmod(0o755)
        for role in launcher.ROLES:
            for project in ("demo", "new_project"):
                for check in (False, True):
                    for options in ("", " --sandbox", " --mode auto"):
                        with self.subTest(role=role, project=project, check=check, options=options):
                            self.permission_agents()
                            self.args.project, self.args.check = project, check
                            setattr(self.args, f"{role}_cmd", shlex.quote(str(binary)) + options)
                            output = io.StringIO()
                            with patch("builtins.input", side_effect=AssertionError("must not request consent")), \
                                 contextlib.redirect_stdout(output):
                                with self.assertRaisesRegex(review.UserError, "agy has no managed pass-cycle.*inherit.*bypass"):
                                    launcher.launch(self.args)
                            self.assertNotIn("implementer:", output.getvalue())
                            self.assertNotIn("reviewer:", output.getvalue())
                            self.assertFalse((self.root / ".agents").exists())
                            self.assertFalse((self.root / ".codex").exists())
                            self.assertFalse((self.root / "projects/new_project").exists())
        self.assertTrue(all(c[0] == "list-sessions" for c in self.calls()))

    def test_agy_noninteractive_and_resume_options_fail_before_launch(self):
        for option in ("--print task", "-p task", "--prompt=task", "-print=task",
                       "--prompt-interactive=task", "-i task", "--continue", "-c",
                       "--conversation=old", "--output-format=json", "--help", "--version", "--",
                       "-", "--=value", "models", "a positional prompt"):
            with self.subTest(option=option), patch.object(launcher.shutil, "which", return_value="/agents/agy"):
                self.args.reviewer_cmd = "agy " + option
                with self.assertRaisesRegex(review.UserError, "fresh interactive session"):
                    launcher.role_command(self.args, "reviewer")
        self.assertFalse((self.root / ".agents").exists())

    def test_agy_option_values_do_not_mask_launch_modes(self):
        for options in ("--model", "--model --print", "--effort ''", "--agent --continue",
                        "--model=", "--effort=", "--effort='   '", "--model=--print",
                        "-model=", "-effort=--print"):
            with self.subTest(options=options), patch.object(launcher.shutil, "which", return_value="/agents/agy"):
                self.args.reviewer_cmd = "agy " + options
                with self.assertRaisesRegex(review.UserError, "requires a nonempty value"):
                    launcher.role_command(self.args, "reviewer")
        with patch.object(launcher.shutil, "which", return_value="/agents/agy"):
            self.args.reviewer_cmd = "agy --model models --agent default --log-file '/tmp/log with spaces'"
            self.assertEqual(launcher.role_command(self.args, "reviewer"),
                             ["/agents/agy", "--model", "models", "--agent", "default", "--log-file", "/tmp/log with spaces"])

    def test_agy_bypass_preserves_single_dash_model_and_effort_options(self):
        binary = Path(self.temp.name) / "agy"
        binary.write_bytes(self.agent.read_bytes())
        binary.chmod(0o755)
        self.args.permissions = "bypass"
        self.args.implementer_cmd = shlex.quote(str(binary)) + " -model chosen -effort high"
        self.args.reviewer_cmd = shlex.quote(str(binary)) + " -model=other -effort=medium"
        self.launch()
        for call, expected in zip([c for c in self.calls() if c[0] == "respawn-pane"], (
            ["-model", "chosen", "-effort", "high"], ["-model=other", "-effort=medium"],
        )):
            subprocess.run(["/bin/sh", "-c", call[-1]], cwd=self.root, check=True)
            actual = json.loads(self.agent_log.read_text())
            self.assertEqual(actual[:-1], [*expected, "--dangerously-skip-permissions", "--prompt-interactive"])
        self.assertFalse((self.root / ".agents/permissions").exists())

    def test_agy_bypass_refuses_competing_permissions(self):
        self.args.permissions = "bypass"
        self.args.implementer_cmd = "agy"
        for option in ("--sandbox", "--mode auto", "--mode=plan", "--dangerously-skip-permissions=false"):
            with self.subTest(option=option), patch.object(launcher.shutil, "which", return_value="/agents/agy"):
                self.args.reviewer_cmd = "agy " + option
                with self.assertRaisesRegex(review.UserError, "bypass permissions accept only"):
                    launcher.launch_commands(self.args)


if __name__ == "__main__":
    unittest.main()
