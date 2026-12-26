#!/usr/bin/env python3
"""Permission setup consent, scope, and native Codex rule evaluation."""

import contextlib
import io
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import agent_review as review
import agent_review_permissions as permissions


class PermissionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve() / "checkout ' with $spaces"
        self.root.mkdir()
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)

    def plan(self, implementer="codex", reviewer="claude", project="demo"):
        return permissions.build_plan(self.root, project, {
            role: [f"/test/{agent}"] + (["--model", "chosen-model", "--effort", "high"] if agent == "claude" else [])
            for role, agent in (("implementer", implementer), ("reviewer", reviewer))
        })

    def apply(self, plan, answer="yes"):
        with patch("builtins.input", return_value=answer) as prompt, contextlib.redirect_stdout(io.StringIO()):
            plan.apply()
        return prompt

    def test_preview_creates_nothing_and_shows_exact_rules_and_limits(self):
        before = list(self.root.rglob("*"))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.plan().preview()
        self.assertEqual(before, list(self.root.rglob("*")))
        for text in ("Existing Codex user/admin grants", "shared by Codex sessions", "--repo", "--kind", "no global settings"):
            self.assertIn(text, out.getvalue())
        self.assertIn("review-analogue uses the reviewed pass 1 scorecard", out.getvalue())
        self.assertIn("both configured local PRGs (up to 4 MiB each)", out.getvalue())
        for line in (
            "Both roles can search project symbols read-only and execute the selected project's tools/trace/run_*.py drivers and analyze_*.py analyzers with desktop access.",
            "Trace grants trust those changing drivers and their dependencies outside the sandbox, including drivers the agent writes during the pass; they do not constrain what the driver itself can do.",
            "Analysis grants also execute trusted project code, including analyzers written during the pass; they are not read-only or restricted to the supplied input/output paths.",
        ):
            self.assertIn(line, out.getvalue().splitlines())

    def test_all_role_combinations_keep_native_models_and_scope_claude_grants(self):
        for implementer in ("codex", "claude"):
            for reviewer in ("codex", "claude"):
                with self.subTest(implementer=implementer, reviewer=reviewer):
                    plan = self.plan(implementer, reviewer)
                    for role, agent in (("implementer", implementer), ("reviewer", reviewer)):
                        command = plan.commands[role]
                        self.assertFalse(any("model_reasoning_effort" in arg for arg in command))
                        if agent == "codex":
                            self.assertNotIn("--model", command)
                            self.assertEqual(command[1:5], ["--sandbox", "workspace-write", "--ask-for-approval", "on-request"])
                            self.assertEqual(command[5:], [
                                "--config", 'approvals_reviewer="user"',
                                "--config", "project_doc_max_bytes=65536",
                            ])
                        else:
                            settings = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])["permissions"]
                            edit = f"Edit(/{self.root}/projects/demo" + ("/tmp" if role == "reviewer" else "") + "/**)"
                            self.assertIn(edit, settings["allow"])
                            for rule in settings["allow"]:
                                self.assertNotIn("Bash(git *)", rule)
                                if role == "reviewer":
                                    self.assertNotIn("commit-project", rule)
                                    self.assertNotIn("stage-project", rule)
                                    self.assertNotIn("start-pass", rule)
                                self.assertNotIn(" add ", rule)
                                self.assertNotIn(" commit ", rule)

    def test_both_codex_roles_fit_the_whole_root_instruction_file_in_bytes(self):
        instructions = self.root / "AGENTS.md"
        instructions.write_text("ü" * 36000, encoding="utf-8")
        for command in self.plan("codex", "codex").commands.values():
            self.assertIn(f"project_doc_max_bytes={instructions.stat().st_size}", command)

    def test_manual_hooks_require_consent_and_preserve_grants(self):
        self.assertNotIn(permissions.REQUEST_LOGGER, self.plan("codex", "codex").files)
        for role in ("implementer", "reviewer"):
            command = {role: ["claude", "--model", "example", "--effort", "high"]}
            name = f"{permissions.DIRECTORY}/{role}.json"
            manual = permissions.build_plan(self.root, "demo", command)
            prior = permissions.build_plan(self.root, "demo", command, "dontAsk")
            settings = json.loads(manual.files[name])
            self.assertEqual(settings["permissions"], json.loads(prior.files[name])["permissions"])
            self.assertEqual(set(settings["hooks"]), {"SessionStart", "PermissionRequest"})
            for hooks in settings["hooks"].values():
                self.assertEqual(shlex.split(hooks[0]["hooks"][0]["command"])[-1], role)

        prior = self.plan()
        del prior.files[permissions.REQUEST_LOGGER]
        name = f"{permissions.DIRECTORY}/reviewer.json"
        settings = json.loads(prior.files[name])
        del settings["hooks"]
        prior.files[name] = json.dumps(settings, indent=2) + "\n"
        self.apply(prior)
        logger = self.root / permissions.REQUEST_LOGGER
        with self.assertRaisesRegex(review.UserError, "declined"):
            self.apply(self.plan(), "no")
        self.assertFalse(logger.exists())
        self.assertEqual((self.root / name).read_text(), prior.files[name])
        self.assertEqual(self.apply(self.plan()).call_count, 1)
        self.assertEqual(self.apply(self.plan()).call_count, 0)
        logger.write_text("changed")
        with self.assertRaisesRegex(review.UserError, "unowned or edited"):
            self.apply(self.plan())

    def test_request_log_refuses_bad_inputs_and_aliased_destinations(self):
        plan = self.plan()
        self.apply(plan)
        settings = json.loads(plan.files[f"{permissions.DIRECTORY}/reviewer.json"])
        hook = settings["hooks"]["PermissionRequest"][0]["hooks"][0]
        logs = self.root / ".agents/logs"
        folder = logs / "tmux-test"
        folder.mkdir(mode=0o700, parents=True)
        target = folder / "permission-requests.jsonl"
        event = '{"hook_event_name":"PermissionRequest","tool_name":"Read"}'

        def refused(payload=event, run=folder.name):
            p = subprocess.run(shlex.split(hook["command"]), env={"NESREV_REVIEW_RUN": run},
                               input=payload, text=True, capture_output=True, timeout=3)
            self.assertEqual((p.returncode, p.stdout, p.stderr), (1, "", "NESrev request log incomplete\n"))

        refused("private malformed input")
        refused('{"hook_event_name":"PreToolUse"}')
        refused(run="../tmux-test")
        self.assertFalse(target.exists())
        outside = self.root / "unrelated"
        outside.write_text("original")
        outside.chmod(0o600)
        target.symlink_to(outside)
        refused()
        target.unlink()
        os.link(outside, target)
        refused()
        self.assertEqual(outside.read_text(), "original")

    @unittest.skipUnless(shutil.which("codex"), "Codex CLI not installed")
    def test_installed_codex_parses_managed_settings_and_rejects_old_spelling(self):
        plan = permissions.build_plan(self.root, "demo", {
            "reviewer": [shutil.which("codex"), "--model", "example", "-c", 'model_reasoning_effort="high"']
        })
        plan.check_codex_commands()
        command = plan.commands["reviewer"]
        command[command.index('approvals_reviewer="user"')] = 'approval_reviewer="user"'
        with self.assertRaisesRegex(review.UserError, "reviewer Codex configuration rejected"):
            plan.check_codex_commands()

    def test_codex_check_fails_closed_on_timeout(self):
        plan = self.plan()
        with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("codex", 10)), \
             self.assertRaisesRegex(review.UserError, "implementer Codex configuration check failed"):
            plan.check_codex_commands()

    def test_review_git_grant_is_scoped_to_project_and_reviewer(self):
        for project in ("demo", "another_demo"):
            prefix = review.script_argv(self.root) + ["review-git", project]
            self.assertIn(prefix, permissions.grants(self.root, project, "reviewer"))
            self.assertNotIn(prefix, permissions.grants(self.root, project, "implementer"))
            for implementer, reviewer in (("codex", "claude"), ("claude", "codex")):
                plan = self.plan(implementer, reviewer, project)
                role = "reviewer" if reviewer == "claude" else "implementer"
                rules = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])["permissions"]["allow"]
                self.assertEqual(f"Bash({shlex.join(prefix)} *)" in rules, role == "reviewer")
                self.assertFalse(any(rule.startswith("Bash(git ") for rule in rules))
                self.assertEqual(json.dumps(prefix) in plan.files[permissions.RULES], reviewer == "codex")
                for verb in ("diff", "log", "show"):
                    self.assertIn(f"{shlex.join(prefix)} {verb}", plan.files[permissions.GUIDE])

    def test_scoped_review_reads_keep_shell_tools_and_other_projects_ungranted(self):
        for implementer, reviewer in (("codex", "claude"), ("claude", "codex")):
            plan = self.plan(implementer, reviewer)
            role = "reviewer" if reviewer == "claude" else "implementer"
            rules = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])["permissions"]["allow"]
            for op in ("review-search", "review-rom", "review-analogue"):
                prefix = review.script_argv(self.root) + [op, "demo"]
                self.assertIn(prefix, permissions.grants(self.root, "demo", "reviewer"))
                self.assertNotIn(prefix, permissions.grants(self.root, "demo", "implementer"))
                self.assertEqual(f"Bash({shlex.join(prefix)} *)" in rules, role == "reviewer")
                self.assertEqual(json.dumps(prefix) in plan.files[permissions.RULES], reviewer == "codex")
                self.assertNotIn(json.dumps(prefix[:-1]), plan.files[permissions.RULES])
                self.assertNotIn(f"Bash({shlex.join(prefix[:-1])} *)", rules)
                self.assertIn(shlex.join(prefix), plan.files[permissions.GUIDE])
            self.assertFalse(any(r.startswith(("Bash(rg ", "Bash(grep ", "Bash(xxd ")) for r in rules))

    def test_analogue_permission_upgrade_needs_owner_consent(self):
        original = self.plan()
        file = f"{permissions.DIRECTORY}/reviewer.json"
        settings = json.loads(original.files[file])
        settings["permissions"]["allow"] = [rule for rule in settings["permissions"]["allow"]
                                            if "review-analogue" not in rule]
        original.files[file] = json.dumps(settings, indent=2) + "\n"
        self.apply(original)
        with self.assertRaisesRegex(review.UserError, "declined"):
            self.apply(self.plan(), "no")
        self.assertEqual((self.root / file).read_text(), original.files[file])
        self.assertEqual(self.apply(self.plan()).call_count, 1)
        self.assertEqual(self.apply(self.plan()).call_count, 0)

    def test_model_options_survive_and_permission_overrides_are_refused(self):
        plan = permissions.build_plan(self.root, "demo", {
            "implementer": ["codex", "--model", "chosen", "--config", 'model_reasoning_effort="high"'],
            "reviewer": ["claude", "--model", "chosen-reviewer", "--effort", "medium"],
        })
        self.assertIn("chosen", plan.commands["implementer"])
        self.assertIn("medium", plan.commands["reviewer"])
        for options in (["--dangerously-bypass-approvals-and-sandbox"], ["--approve-for-me"],
                        ["--sandbox", "danger-full-access"], ["--config", "approval_policy=\"never\""],
                        ["--config", "model_reasoning_effort=\"high\"\napproval_policy=\"never\""],
                        ["--settings", "evil.json"], ["--permission-mode", "bypassPermissions"]):
            with self.subTest(options=options), self.assertRaises(review.UserError):
                permissions.build_plan(self.root, "demo", {"implementer": ["codex", *options]})

    def test_claude_sources_and_explicit_selections_for_both_roles(self):
        for mode in ("default", "dontAsk"):
            commands = {role: ["claude", "--model=chosen", "--effort", "high"]
                        for role in ("implementer", "reviewer")}
            plan = permissions.build_plan(self.root, "demo", commands, mode)
            receipt = plan.receipt()
            for role in commands:
                command = plan.commands[role]
                self.assertEqual(shlex.split(shlex.join(command)), command)
                self.assertEqual(command[command.index("--setting-sources") + 1], "project")
                self.assertEqual(command.count("--setting-sources"), 1)
                record = receipt["launch_configuration"][role]
                self.assertEqual(record["profile"], "pass-cycle")
                self.assertEqual(record["setting_sources_arguments"], ["project"])
                self.assertEqual(record["excluded_settings_sources"], ["user", "local"])
                self.assertEqual(record["permission_mode_arguments"], [mode])
                self.assertEqual(record["model_arguments"], ["chosen"])
                self.assertEqual(record["effort_arguments"], ["high"])
                self.assertEqual(record["settings_arguments"], [str(self.root / permissions.DIRECTORY / f"{role}.json")])
                self.assertIsNone(record["observed_setting_sources"])
                self.assertIn("account connectors", record["remaining_ambient_inputs"])

    def test_project_source_refuses_untracked_inputs_including_ignored_files(self):
        (self.root / ".git/info/exclude").write_text(".claude/\n")
        for name in ("settings.json", "rules/instructions.md", "plugins/example.json"):
            path = self.root / ".claude" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("{}\n")
            for implementer, reviewer in (("claude", "codex"), ("codex", "claude")):
                with self.subTest(name=name, implementer=implementer), self.assertRaisesRegex(review.UserError, "must be committed"):
                    self.plan(implementer, reviewer)
            path.unlink()
        self.assertFalse((self.root / ".agents").exists())
        self.plan("codex", "codex")

    def test_project_source_records_committed_inputs_and_instruction_hash(self):
        path = self.root / ".claude/settings.json"
        path.parent.mkdir()
        content = '{"permissions":{"allow":[]}}\n'
        path.write_text(content)
        instructions = self.root / "AGENTS.md"
        instructions.write_text("Repository instruction fixture.\n")
        subprocess.run(["git", "add", ".claude/settings.json", "AGENTS.md"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                        "-c", "commit.gpgsign=false", "commit", "-qm", "Record project inputs"], cwd=self.root, check=True)
        local = self.root / ".claude/settings.local.json"
        local.write_text('{"permissions":{"allow":["Bash(python3:*)"]}}')
        plan = self.plan("claude", "claude")
        for role in ("implementer", "reviewer"):
            record = plan.receipt()["launch_configuration"][role]
            self.assertEqual(record["project_files"], {".claude/settings.json": hashlib.sha256(content.encode()).hexdigest()})
            self.assertEqual(record["repository_instructions"]["AGENTS.md_sha256"], hashlib.sha256(instructions.read_bytes()).hexdigest())
            self.assertIsNone(record["repository_instructions"]["observed_loading"])
        for staged in (False, True):
            with self.subTest(staged=staged):
                path.write_text('{"permissions":{"allow":["Bash(make:*)"]}}')
                if staged:
                    subprocess.run(["git", "add", ".claude/settings.json"], cwd=self.root, check=True)
                    path.write_text(content)
                with self.assertRaisesRegex(review.UserError, "must be committed"):
                    self.plan()
                subprocess.run(["git", "restore", "--staged", "--worktree", ".claude/settings.json"], cwd=self.root, check=True)
        path.unlink()
        with self.assertRaisesRegex(review.UserError, "must be committed"):
            self.plan()
        path.symlink_to(local)
        with self.assertRaisesRegex(review.UserError, "non-symlinked"):
            self.plan()
        path.unlink()
        subprocess.run(["git", "add", ".claude/settings.json"], cwd=self.root, check=True)
        with self.assertRaisesRegex(review.UserError, "must be committed"):
            self.plan()

    def test_project_input_added_during_consent_refuses_before_installation(self):
        plan = self.plan()
        def change(_):
            path = self.root / ".claude/settings.json"
            path.parent.mkdir()
            path.write_text("{}\n")
            return "yes"
        with patch("builtins.input", side_effect=change), contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(review.UserError, "must be committed"):
            plan.apply()
        self.assertFalse((self.root / permissions.RECEIPT).exists())
        self.assertFalse((self.root / permissions.RULES).exists())

    def test_claude_missing_duplicate_or_overridden_configuration_refuses(self):
        for role in ("implementer", "reviewer"):
            for options in ([], ["--model", "chosen"], ["--effort", "high"],
                            ["--model", "one", "--model=two", "--effort", "high"],
                            ["--model", "one", "--effort", "high", "--effort=low"]):
                with self.subTest(role=role, options=options), self.assertRaisesRegex(review.UserError, "exactly one explicit"):
                    permissions.build_plan(self.root, "demo", {role: ["claude", *options]})
            for overrides in (["--setting-sources", "user"], ["--settings", "extra.json"],
                              ["--permission-mode", "bypassPermissions"]):
                with self.subTest(role=role, overrides=overrides), self.assertRaisesRegex(review.UserError, "only model/effort"):
                    permissions.build_plan(self.root, "demo", {
                        role: ["claude", "--model", "chosen", "--effort", "high", *overrides],
                    })
        self.assertFalse((self.root / ".agents").exists())

    def test_legacy_receipt_requires_consent_without_editing_ambient_settings(self):
        plan = self.plan()
        self.apply(plan)
        local = self.root / ".claude/settings.local.json"
        local.parent.mkdir()
        ambient = '{"permissions":{"allow":["Bash(python3:*)","Bash(truncate:*)"]}}\n'
        local.write_text(ambient)
        legacy = plan.receipt()
        legacy["version"] = 1
        del legacy["launch_configuration"]
        command = legacy["commands"]["reviewer"]
        at = command.index("--setting-sources")
        del command[at:at + 2]
        (self.root / permissions.RECEIPT).write_text(json.dumps(legacy))
        fresh = self.plan()
        self.assertEqual(self.apply(fresh).call_count, 1)
        self.assertEqual(local.read_text(), ambient)
        self.assertEqual(json.loads((self.root / permissions.RECEIPT).read_text()), fresh.receipt())
        self.assertNotIn("Bash(python3:*)", fresh.files[f"{permissions.DIRECTORY}/reviewer.json"])

    def test_permission_mode_change_requires_consent_without_changing_grants(self):
        original = self.plan()
        self.apply(original)
        changed = permissions.build_plan(self.root, "demo", {
            "implementer": ["/test/codex"],
            "reviewer": ["/test/claude", "--model", "chosen-model", "--effort", "high"],
        }, "dontAsk")
        expected = original.files.copy()
        del expected[permissions.REQUEST_LOGGER]
        name = f"{permissions.DIRECTORY}/reviewer.json"
        config = json.loads(expected[name])
        del config["hooks"]
        expected[name] = json.dumps(config, indent=2) + "\n"
        self.assertEqual(changed.files, expected)
        self.assertEqual(self.apply(changed).call_count, 1)
        self.assertFalse((self.root / permissions.REQUEST_LOGGER).exists())
        with self.assertRaisesRegex(review.UserError, "default or dontAsk"):
            permissions.build_plan(self.root, "demo", {}, "bypassPermissions")

    def test_reviewer_wrapper_rules_are_exact_and_role_scoped(self):
        for project in ("demo", "legacy_demo"):
            expected = {
                f"Bash(make project-regenerate-check PROJECT={project})",
                f"Bash(make project-regenerate-check PROJECT={project} ALLOW_TRAILING_BYTES=1 REGENERATE_DIFF_MAX_LINES=4000)",
                f"Bash(make project-regenerate-check PROJECT={project} ALLOW_TRAILING_BYTES=1 REGENERATE_DIFF_MAX_LINES=100000)",
                f"Bash(make project-hidden-code-scan PROJECT={project})",
            }
            for mode in ("default", "dontAsk"):
                plan = permissions.build_plan(self.root, project, {
                    role: ["claude", "--model", "chosen", "--effort", "high"]
                    for role in ("implementer", "reviewer")
                }, mode)
                for role in ("implementer", "reviewer"):
                    settings = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])["permissions"]
                    make_rules = [rule for rule in settings["allow"] if rule.startswith("Bash(make")]
                    with self.subTest(project=project, mode=mode, role=role):
                        self.assertEqual(set(make_rules), expected if role == "reviewer" else set())
                        self.assertEqual(len(make_rules), 4 if role == "reviewer" else 0)
            codex = self.plan("codex", "codex", project)
            self.assertNotIn('"make"', codex.files[permissions.RULES])
        for invalid in ("demo *", "demo;echo", "demo/SHELL=x", "demo\nother", "demo?", "demo[ab]"):
            with self.subTest(project=invalid), self.assertRaisesRegex(review.UserError, "invalid project slug"):
                permissions.claude_reviewer_wrapper_rules(invalid)

    def test_new_wrapper_grants_require_fresh_consent(self):
        old = self.plan()
        name = f"{permissions.DIRECTORY}/reviewer.json"
        settings = json.loads(old.files[name])
        settings["permissions"]["allow"] = [rule for rule in settings["permissions"]["allow"]
                                            if not rule.startswith("Bash(make")]
        old.files[name] = json.dumps(settings, indent=2) + "\n"
        self.apply(old)
        before = {name: (self.root / name).read_bytes() for name in [*old.files, permissions.RECEIPT]}
        updated = self.plan()
        with self.assertRaisesRegex(review.UserError, "declined"):
            self.apply(updated, "no")
        self.assertEqual(before, {name: (self.root / name).read_bytes() for name in before})
        self.assertEqual(self.apply(updated).call_count, 1)
        self.assertEqual((self.root / name).read_text(), updated.files[name])
        self.assertEqual(self.apply(updated).call_count, 0)

    @unittest.skipUnless(os.environ.get("NESREV_TEST_CLAUDE_CLI"), "opt-in offline Claude argument check")
    def test_native_claude_accepts_project_source_and_rejects_invalid_sources_offline(self):
        binary = os.environ["NESREV_TEST_CLAUDE_CLI"]
        accepted = subprocess.run([binary, "--setting-sources", "project", "--version"],
                                  text=True, capture_output=True, timeout=15)
        self.assertEqual(accepted.returncode, 0, accepted.stderr)
        rejected = subprocess.run([binary, "--setting-sources", "invalid-source", "--version"],
                                  text=True, capture_output=True, timeout=15)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("Invalid setting source", rejected.stderr)

    def test_native_agent_errors_name_only_supported_profile_agents(self):
        for profile, supported in (("pass-cycle", "codex or claude"), ("bypass", "codex, claude, or agy")):
            with self.subTest(profile=profile), self.assertRaises(review.UserError) as error:
                permissions.native_agent(["custom-wrapper"], profile)
            self.assertEqual(str(error.exception),
                             f"{profile} permissions require {supported}; use --permissions inherit for wrappers")

    def test_native_model_and_effort_values_must_be_nonempty_and_not_options(self):
        for agent in ("codex", "claude", "agy"):
            flags = ("--model",) if agent == "codex" else ("--model", "--effort")
            if agent == "agy":
                flags += ("-model", "-effort")
            for flag in flags:
                for value in ("", "   ", "--print"):
                    for options in ([flag, value], [f"{flag}={value}"]):
                        with self.subTest(agent=agent, options=options), self.assertRaisesRegex(review.UserError, "nonempty value"):
                            permissions.native_agent([agent, *options], "bypass")
                for options in ([flag, "chosen"], [f"{flag}=chosen"]):
                    self.assertEqual(permissions.native_agent([agent, *options], "bypass"), agent)

    def test_start_pass_project_cannot_override_granted_project(self):
        for project in ("demo", "legacy_demo"):
            grant, = [argv for argv in permissions.grants(self.root, project, "implementer")
                      if "start-pass" in argv]
            args = review.build_parser().parse_args([
                *grant[len(review.script_argv(self.root)):], "--pass-id", "1",
            ])
            self.assertEqual(args.project, project)
            for override in (("--project", "other"), ("--project=other",), ("--pro=other",)):
                with self.subTest(project=project, override=override):
                    result = subprocess.run([*grant, *override, "--pass-id", "1"],
                                            cwd=self.root, text=True, capture_output=True)
                    self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                    self.assertIn("--project must be supplied exactly once", result.stderr)
                    self.assertFalse((self.root / ".agents").exists())

    def test_initial_handoff_recovery_is_an_implementer_grant(self):
        grant = review.script_argv(self.root) + ["ready"]
        self.assertIn(grant, permissions.grants(self.root, "demo", "implementer"))
        self.assertNotIn(grant, permissions.grants(self.root, "demo", "reviewer"))
        args = review.build_parser().parse_args([
            "ready", "--head", "HEAD", "--note", "repair.md", "--generate-packet",
        ])
        self.assertEqual(args.head, "HEAD")
        self.assertTrue(args.generate_packet)

    def test_decline_and_eof_do_not_install_anything(self):
        for answer in ("", "no", "y"):
            with self.assertRaisesRegex(review.UserError, "declined"):
                self.apply(self.plan(), answer)
        with patch("builtins.input", side_effect=EOFError), contextlib.redirect_stdout(io.StringIO()), self.assertRaises(EOFError):
            self.plan().apply()
        self.assertFalse((self.root / ".agents").exists())
        self.assertFalse((self.root / ".codex").exists())

    def test_install_is_local_ignored_and_reused_without_another_prompt(self):
        plan = self.plan()
        self.assertEqual(self.apply(plan).call_count, 1)
        self.assertEqual(self.apply(plan).call_count, 0)
        for name in [*plan.files, permissions.RECEIPT]:
            subprocess.run(["git", "check-ignore", "-q", name], cwd=self.root, check=True)
        self.assertEqual(json.loads((self.root / permissions.RECEIPT).read_text()), plan.receipt())

    def test_checkout_status_grant_and_guide_cover_both_roles_and_projects(self):
        for project in ("demo", "legacy_demo"):
            for agent in ("codex", "claude"):
                plan = self.plan(agent, agent, project)
                command = review.script_argv(self.root) + ["checkout-status"]
                for role in ("implementer", "reviewer"):
                    self.assertIn(command, permissions.grants(self.root, project, role))
                    if agent == "claude":
                        rules = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])
                        self.assertIn(f"Bash({shlex.join(command)} *)", rules["permissions"]["allow"])
                self.assertIn(shlex.join(command), plan.files[permissions.GUIDE])
                self.assertIn("without extra arguments", plan.files[permissions.GUIDE])
                self.assertIn("commit_gpg_sign", plan.files[permissions.GUIDE])

    def test_documented_git_commands_create_a_local_commit_from_another_cwd(self):
        for key, value in (("user.name", "Test"), ("user.email", "test@example.invalid"), ("commit.gpgsign", "false")):
            subprocess.run(["git", "-C", str(self.root), "config", key, value], check=True)
        source = self.root / "projects/demo/source.asm"
        source.parent.mkdir(parents=True)
        (source.parent / "project.conf").write_text('PROJECT_NAME="demo"\n')
        source.write_text("RunGame:\n  RTS\n")
        message = self.root / "projects/demo/tmp/commit-message.txt"
        message.parent.mkdir()
        message.write_text("Describe game entry point\n")
        add, commit = permissions.grants(self.root, "demo", "implementer")[1:3]
        subprocess.run([*add, "projects/demo/source.asm"], cwd=Path(self.temp.name), check=True)
        subprocess.run(commit, cwd=Path(self.temp.name), check=True, capture_output=True)
        subject = subprocess.check_output(["git", "-C", str(self.root), "log", "-1", "--format=%s"], text=True)
        self.assertEqual(subject.strip(), "Describe game entry point")

    def test_project_operations_grants_scope_roles_projects_and_guidance(self):
        for project in ("demo", "legacy_demo"):
            for agent in ("codex", "claude"):
                plan = self.plan(agent, agent, project)
                search = review.script_argv(self.root) + ["find-project-symbols", project]
                trace = review.script_argv(self.root) + ["trace-project", project]
                analysis = review.script_argv(self.root) + ["analyze-project", project]
                for role in ("implementer", "reviewer"):
                    grants = permissions.grants(self.root, project, role)
                    self.assertIn(search, grants)
                    self.assertIn(trace, grants)
                    self.assertIn(analysis, grants)
                    if agent == "claude":
                        settings = json.loads(plan.files[f"{permissions.DIRECTORY}/{role}.json"])
                        allowed = settings["permissions"]["allow"]
                        self.assertIn(f"Bash({shlex.join(search)} *)", allowed)
                        self.assertIn(f"Bash({shlex.join(trace)} *)", allowed)
                        self.assertIn(f"Bash({shlex.join(analysis)} *)", allowed)
                for text in (shlex.join(search), shlex.join(trace), shlex.join(analysis), "outside the Codex sandbox", "permission mode"):
                    self.assertIn(text, plan.files[permissions.GUIDE])
                self.assertIn(
                    "The trace and analysis grants trust the selected project's changing Python tools and their dependencies, "
                    "including desktop access outside the Codex sandbox. Both roles receive them; they are not a sandbox "
                    "around that code.",
                    plan.files[permissions.GUIDE],
                )
                self.assertNotIn("implementer-owned", plan.files[permissions.GUIDE])

    def test_project_or_role_change_requires_fresh_consent_and_removes_old_owned_rules(self):
        self.apply(self.plan())
        changed = self.plan("claude", "claude", project="another")
        self.assertEqual(self.apply(changed).call_count, 1)
        self.assertFalse((self.root / permissions.RULES).exists())
        self.assertIn("another", (self.root / permissions.GUIDE).read_text())

    def test_missing_file_requires_reconfirmation(self):
        plan = self.plan()
        self.apply(plan)
        (self.root / permissions.RULES).unlink()
        self.assertEqual(self.apply(plan).call_count, 1)

    def test_unowned_and_edited_files_are_not_overwritten(self):
        path = self.root / permissions.RULES
        path.parent.mkdir(parents=True)
        path.write_text("user configuration")
        with self.assertRaisesRegex(review.UserError, "unowned or edited"):
            self.apply(self.plan())
        path.unlink()
        self.apply(self.plan())
        path.write_text("user modification")
        with self.assertRaisesRegex(review.UserError, "unowned or edited"):
            self.apply(self.plan())
        self.assertEqual(path.read_text(), "user modification")

    def test_symlinks_and_receipt_path_injection_are_refused(self):
        outside = Path(self.temp.name) / "outside"
        outside.mkdir()
        (self.root / ".codex").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(review.UserError, "symlinks"):
            self.apply(self.plan())
        self.assertFalse(list(outside.iterdir()))
        (self.root / ".codex").unlink()
        self.apply(self.plan())
        receipt = self.root / permissions.RECEIPT
        value = json.loads(receipt.read_text())
        value["files"]["../../outside"] = "fake"
        receipt.write_text(json.dumps(value))
        with self.assertRaisesRegex(review.UserError, "invalid permission receipt"):
            self.apply(self.plan())

    def test_file_changed_during_confirmation_is_not_overwritten(self):
        plan = self.plan()
        def change(_):
            target = self.root / permissions.RULES
            target.parent.mkdir(parents=True)
            target.write_text("concurrent configuration")
            return "yes"
        with patch("builtins.input", side_effect=change), contextlib.redirect_stdout(io.StringIO()), self.assertRaises(review.UserError):
            plan.apply()
        self.assertFalse((self.root / permissions.RECEIPT).exists())

    def test_claude_wildcard_paths_are_not_treated_as_literal(self):
        for char in "*?[]\\":
            with self.subTest(char=char), self.assertRaisesRegex(review.UserError, "pattern characters"):
                permissions.build_plan(self.root / f"bad{char}path", "demo", {
                    "reviewer": ["claude", "--model", "chosen", "--effort", "high"],
                })

    @unittest.skipUnless(shutil.which("codex"), "Codex CLI not installed")
    def test_native_codex_policy_allows_exact_handoffs_but_not_generic_execution(self):
        plan = self.plan("codex", "codex")
        rules = Path(self.temp.name) / "generated.rules"
        rules.write_text(plan.files[permissions.RULES])
        def decision(argv, extra=()):
            command = [shutil.which("codex"), "execpolicy", "check", "--rules", str(rules)]
            for file in extra:
                command.extend(["--rules", str(file)])
            result = subprocess.run([*command, "--", *argv], text=True, capture_output=True, check=True)
            return json.loads(result.stdout).get("decision")
        for role in ("implementer", "reviewer"):
            for argv in permissions.grants(self.root, "demo", role):
                with self.subTest(argv=argv):
                    self.assertEqual(decision(argv), "allow")
                    self.assertEqual(shlex.split(shlex.join(argv)), argv)
        for verb in ("diff", "log", "show"):
            self.assertEqual(decision(review.script_argv(self.root) + ["review-git", "demo", verb]), "allow")
            self.assertNotEqual(decision(["git", verb, "--output=out"]), "allow")
        for args in (["search", "Token"], ["compare", "0x210", "32"]):
            self.assertEqual(decision(review.script_argv(self.root) + ["review-analogue", "demo", *args]), "allow")
        unsafe = ([sys.executable, "-c", "print('unrelated')"], ["bash", "-c", "echo unrelated"],
                  ["rg", "anything"], ["xxd", "file"],
                  review.script_argv(self.root) + ["review-analogue", "other", "search", "Token"],
                  review.script_argv(self.root) + ["review-search", "other", "projects/other/file", "match"],
                  review.script_argv(self.root) + ["review-rom", "other", "0", "16"],
                  review.script_argv(self.root) + ["review-git", "other", "diff"],
                  review.script_argv(self.root) + ["trace-project", "other", "run_probe.py", "--"],
                  review.script_argv(self.root) + ["analyze-project", "other", "analyze_probe.py", "--"],
                  review.script_argv(self.root) + ["analyze-project", "demo_extended", "analyze_probe.py", "--"],
                  review.script_argv(self.root) + ["find-project-symbols", "other", "projects/other/source.asm", "Entry"],
                  ["git", "-C", str(self.root), "commit", "--amend"], ["make", "arbitrary-target"],
                  review.script_argv(self.root) + ["watch", "--notify", "arbitrary-command"],
                  review.script_argv(self.root / "other") + ["approve"],
                  ["git", "-C", str(self.root / "other"), "add", "--", "."])
        for argv in unsafe:
            with self.subTest(argv=argv):
                self.assertNotEqual(decision(argv), "allow")
        inherited = Path(self.temp.name) / "inherited.rules"
        inherited.write_text('prefix_rule(pattern=["git"], decision="allow")\n')
        self.assertEqual(decision(["git", "push"], [inherited]), "forbidden")
        self.assertEqual(decision(["git", "-C", str(self.root), "reset", "--hard"], [inherited]), "prompt")
        for git in (["git"], ["git", "-C", str(self.root)]):
            # Prefix rules cannot exempt read-only forms from the broad prompt.
            self.assertEqual(decision(git + ["branch", "--show-current"]), "prompt")
            for operation in (["branch", "new-branch"], ["branch", "-D", "old-branch"],
                              ["branch", "-f", "topic", "HEAD"], ["branch", "-m", "new-name"],
                              ["config", "user.name", "Changed"],
                              ["worktree", "add", "/tmp/other"]):
                self.assertEqual(decision(git + operation, [inherited]), "prompt")
            for path in (".", "*", "-A", "projects/demo/", "projects/other/source.asm", ":(top)*"):
                for operation in (["add", "--", path],
                                  ["commit", "--file", "projects/demo/tmp/commit-message.txt", "--", path]):
                    with self.subTest(git=git, operation=operation):
                        self.assertEqual(decision(git + operation), "prompt")
                        self.assertEqual(decision(git + operation, [inherited]), "prompt")

    def test_upgrading_raw_git_profile_requires_consent_and_replaces_old_rules(self):
        old = self.plan()
        prefix = '["git", "-C", ' + json.dumps(str(self.root)) + ', "add", "--"]'
        old.files[permissions.RULES] += f'prefix_rule(pattern={prefix}, decision="allow")\n'
        self.apply(old)
        updated = self.plan()
        self.assertEqual(self.apply(updated).call_count, 1)
        self.assertEqual((self.root / permissions.RULES).read_text(), updated.files[permissions.RULES])


if __name__ == "__main__":
    unittest.main()
