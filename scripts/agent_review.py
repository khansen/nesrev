#!/usr/bin/env python3
"""Local project-pass review handoff state machine.

The script deliberately avoids judging pass quality. It records whose turn it
is, points both agents at the packet/review artifacts, and optionally notifies a
manually started worker loop when state changes.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shlex
import stat
import subprocess
import sys
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path
from typing import Any

from process_friction import (
    FrictionError, atomic_write, empty_candidate, queue_candidates, queue_sections,
    read_receipts, structural_lines, unfenced_lines, untriaged_body,
)
import review_packet_evidence as packet_evidence
from reference_review import planning_scope, validate_gold_assessment


VALID_STATUSES = {
    "IMPLEMENTING",
    "READY_FOR_REVIEW",
    "CHANGES_REQUESTED",
    "READY_FOR_REREVIEW",
    "APPROVED",
    "REVIEW_ROUNDS_EXHAUSTED",
}

REVIEW_READY_STATUSES = {"READY_FOR_REVIEW", "READY_FOR_REREVIEW"}
IMPLEMENTER_TURN_STATUSES = {
    "CHANGES_REQUESTED",
    "APPROVED",
    "REVIEW_ROUNDS_EXHAUSTED",
}

REJECTED_PREFIXES = (
    ".agents/",
    "agent_playbook/",
    "scripts/",
    "tests/",
)
REJECTED_EXACT = {"AGENTS.md", "Makefile"}
RUN_ID_RE = re.compile(r"^[A-Za-z0-9._-]+$")
PROJECT_RE = re.compile(r"^[A-Za-z0-9_-]+$")
PASS_ID_RE = re.compile(r"^[0-9]+$")
PACKET_LXXXX_FAILURE_RE = re.compile(
    r"(?m)^FAIL: [0-9]+ distinct LXXXX/LXXXXX labels \([0-9]+ refs\)$"
)
LEARNING_HEADING_RE = re.compile(r"^(#{1,6})\s+Learning Candidates\s*$", re.IGNORECASE)
LEARNING_CANDIDATE_GUIDANCE = (
    "Include a `## Learning Candidates` section for new unresolved process, harness, "
    "or tooling friction. If there are no new candidates, write exactly `_None._` "
    "alone in the section, without an explanation. Put references to already-queued "
    "issues and status explanations elsewhere; record a recurrence only when it "
    "adds new evidence. No proposed fix is required. "
    "Include approval interruptions or permission-mode changes that required operator intervention; "
    "distinguish approval requests from confirmed prompts and emulator failures. "
    "Say unknown when the harness does not expose whether a human approved. "
    "Do not record already-fixed friction or completed-work history."
)
RUNTIME_EXCLUDE_PATTERNS = (
    ".agents/current.json",
    ".agents/runs/",
    ".agents/logs/",
    ".agents/reference_intake/",
    ".agents/permissions/",
    ".codex/rules/nesrev-pass-cycle.rules",
)


class UserError(Exception):
    pass


def repo_root() -> Path:
    return Path(run_git(["rev-parse", "--show-toplevel"]).strip())


def run_git(args: list[str], *, cwd: Path | None = None) -> str:
    try:
        return subprocess.check_output(
            ["git", *args],
            cwd=str(cwd) if cwd else None,
            stderr=subprocess.PIPE,
            text=True,
        )
    except subprocess.CalledProcessError as exc:
        msg = exc.stderr.strip() or "git command failed"
        raise UserError(msg) from exc


def git_commit(ref: str, root: Path) -> str:
    return run_git(["rev-parse", "--verify", f"{ref}^{{commit}}"], cwd=root).strip()


def state_path(root: Path) -> Path:
    return root / ".agents" / "current.json"


def git_path(root: Path, path: str) -> Path:
    out = run_git(["rev-parse", "--git-path", path], cwd=root).strip()
    result = Path(out)
    if not result.is_absolute():
        result = root / result
    return result


def rel(root: Path, path: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def resolve_path(root: Path, value: str) -> Path:
    path = Path(value)
    if not path.is_absolute():
        path = root / path
    return path


def ensure_repo_contained(root: Path, path: Path, label: str) -> Path:
    root_resolved = root.resolve()
    path_resolved = path.resolve()
    try:
        path_resolved.relative_to(root_resolved)
    except ValueError as exc:
        raise UserError(f"{label} must stay inside repository: {path}") from exc
    return path


def script_argv(root: Path) -> list[str]:
    return [sys.executable, str(Path(__file__).resolve()), "--repo", str(root.resolve())]


def script_command(root: Path) -> str:
    return shlex.join(script_argv(root))


def checkout_status_guidance(root: Path) -> str:
    return (
        "With scoped pass-cycle permissions, use "
        f"`{script_command(root)} checkout-status` without extra arguments to inspect "
        "the live branch, HEAD and working-tree changes before work or a commit. "
        "It works without review state. `status` reports the saved review handoff instead. "
        "`commit_gpg_sign` reports Git's signing preference for `commit-project` (false by default). "
        "If it is null or conflicts with the requested signing policy, stop before committing and ask the owner. "
        "Raw git branch/config/worktree commands can prompt even for inspection."
    )


def review_git_guidance(root: Path, project: str) -> str:
    tool = f"{script_command(root)} review-git {project}"
    return (
        "With scoped pass-cycle permissions, reviewers can inspect the committed project changes. "
        f"Run `{tool} diff` for the review range, `{tool} log` for its commits, "
        f"or `{tool} show` for the review head's patch. "
        f"Each command can take one file under `projects/{project}/`. "
        "Use a standalone command without pipes, Git flags or revisions."
    )


def project_operations_guidance(root: Path, project: str) -> str:
    command = script_command(root)
    return (
        "For source inspection, use native read/search tools only when available in this session. "
        "For literal symbol searches, use "
        f"`{command} find-project-symbols {project} projects/{project}/asm/<file>.asm SymbolA SymbolB` "
        "as one standalone command instead of a shell loop. This searches whole symbol tokens read-only "
        "and works without a native Grep tool. For expressions during review, follow the "
        "reviewer's scoped inspection guide. "
        "Both roles run existing project analyzers through "
        f"`{command} analyze-project {project} analyze_<scenario>.py -- <analyzer arguments>` "
        "and bounded desktop captures through "
        f"`{command} trace-project {project} run_<scenario>.py -- <driver arguments>`; "
        "this invokes the selected project's tools/trace driver from the repository root. "
        "For Codex, request sandbox escalation on that exact command so the installed grant can apply. "
        "Keep commands that may prompt separate from routine reads. If a supported command still prompts, "
        "report its exact spelling and permission mode; do not change modes or command forms to evade it."
    )


def read_state(root: Path) -> dict[str, Any]:
    path = state_path(root)
    if not path.exists():
        raise UserError("agent review state is not initialized; run init first")
    data = json.loads(path.read_text())
    status = data.get("status")
    if status not in VALID_STATUSES:
        raise UserError(f"invalid status in current.json: {status!r}")
    run_id = data.get("run_id")
    if not isinstance(run_id, str) or not RUN_ID_RE.fullmatch(run_id):
        raise UserError(f"invalid run_id in current.json: {run_id!r}")
    project = data.get("project")
    if project is not None and (
        not isinstance(project, str) or not PROJECT_RE.fullmatch(project)
    ):
        raise UserError(f"invalid project in current.json: {project!r}")
    return data


def write_state(root: Path, state: dict[str, Any]) -> None:
    path = state_path(root)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def ensure_runtime_excludes(root: Path) -> None:
    exclude_path = git_path(root, "info/exclude")
    exclude_path.parent.mkdir(parents=True, exist_ok=True)
    existing = exclude_path.read_text() if exclude_path.exists() else ""
    missing = [
        pattern
        for pattern in RUNTIME_EXCLUDE_PATTERNS
        if pattern not in existing.splitlines()
    ]
    if not missing:
        return
    with exclude_path.open("a") as fh:
        if existing and not existing.endswith("\n"):
            fh.write("\n")
        fh.write("\n# Local agent-review handoff runtime state\n")
        for pattern in missing:
            fh.write(f"{pattern}\n")


def run_dir(root: Path, state: dict[str, Any]) -> Path:
    return root / ".agents" / "runs" / state["run_id"]


def project_review_archive_path(root: Path, state: dict[str, Any], pass_id: str) -> Path:
    project = state.get("project")
    if not project:
        raise UserError("archive requires a project in state")
    return (
        root
        / "projects"
        / project
        / "docs"
        / "reverse_engineering"
        / "reviews"
        / f"pass-{pass_id}.md"
    )


def project_process_friction_path(root: Path, state: dict[str, Any]) -> Path:
    project = state.get("project")
    if not project:
        raise UserError("learning archive requires a project in state")
    return root / "projects" / project / "PROCESS_FRICTION.md"


def reject_path(path: str) -> bool:
    if path in REJECTED_EXACT:
        return True
    if "/" not in path and path.endswith("_SPEC.md"):
        return True
    return any(path.startswith(prefix) for prefix in REJECTED_PREFIXES)


def changed_paths(root: Path, base_sha: str, head_sha: str) -> list[str]:
    out = run_git(["diff", "--name-only", f"{base_sha}..{head_sha}"], cwd=root)
    return [line for line in out.splitlines() if line]


def rejected_paths_for_range(root: Path, base_sha: str, head_sha: str) -> list[str]:
    return [path for path in changed_paths(root, base_sha, head_sha) if reject_path(path)]


def ensure_project_pass_range(root: Path, base_sha: str, head_sha: str) -> None:
    rejected = rejected_paths_for_range(root, base_sha, head_sha)
    if not rejected:
        return
    lines = [
        "range touches process/tooling paths; use process review or split the range",
        *[f"  - {path}" for path in rejected],
    ]
    raise UserError("\n".join(lines))


def ensure_clean_tracked(root: Path) -> None:
    # Articles are not inputs to project gates; preserve their worktree and index.
    paths = ["--", ".", ":(exclude)articles/"]
    unstaged = subprocess.run(["git", "diff", "--quiet", *paths], cwd=root)
    staged = subprocess.run(["git", "diff", "--cached", "--quiet", *paths], cwd=root)
    if unstaged.returncode != 0 or staged.returncode != 0:
        raise UserError("tracked working tree changes would make handoff stale")


def ensure_head(root: Path, head_sha: str) -> None:
    current = run_git(["rev-parse", "HEAD"], cwd=root).strip()
    if current != head_sha:
        raise UserError(
            "review head must be checked out before handoff\n"
            f"current HEAD: {current}\nreview HEAD:  {head_sha}"
        )


def require_file(root: Path, value: str, label: str) -> str:
    path = resolve_path(root, value)
    if not path.exists():
        raise UserError(f"{label} does not exist: {value}")
    return rel(root, path)


def validate_packet_head(root: Path, packet: str, expected_head: str) -> None:
    path = resolve_path(root, packet)
    text = path.read_text()
    try:
        packet_head = packet_evidence.packet_head(text)
    except packet_evidence.PacketError as exc:
        raise UserError(str(exc)) from exc
    if packet_head != expected_head.lower():
        raise UserError(
            "packet review head does not match state\n"
            f"packet: {packet_head}\nstate:  {expected_head}"
        )


def packet_verify_gate(root: Path, packet: str) -> tuple[str, int | None]:
    path = resolve_path(root, packet)
    text = path.read_text()
    try:
        body, record = packet_evidence.gate_evidence(text, "project-verify")
        return body, record["exit_status"]
    except packet_evidence.PacketError as exc:
        raise UserError(str(exc)) from exc


def packet_verify_gate_failed_on_lxxxx(root: Path, packet: str) -> bool:
    try:
        body, status = packet_verify_gate(root, packet)
    except UserError:
        return False
    return status != 0 and bool(PACKET_LXXXX_FAILURE_RE.search(body))


def validate_packet_verify_gate(root: Path, packet: str) -> None:
    _body, status = packet_verify_gate(root, packet)
    if status != 0:
        raise UserError(f"packet Project Verify Gate exit status is nonzero: {status}")


def validate_packet(root: Path, packet: str, expected_head: str, project: str | None = None) -> bytes:
    data = resolve_path(root, packet).read_bytes()
    text = data.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    try:
        packet_evidence.validate_packet(text, expected_head, project)
    except packet_evidence.PacketError as exc:
        raise UserError(str(exc)) from exc
    return data


def verdict_in_file(root: Path, review_file: str, verdict: str) -> None:
    text = resolve_path(root, review_file).read_text()
    verdict_re = re.compile(rf"(?im)^Verdict:\s*{re.escape(verdict)}\s*$")
    if not verdict_re.search(text):
        raise UserError(f"review file must contain 'Verdict: {verdict}'")


def prompt_path_for(root: Path, state: dict[str, Any], role: str, status: str) -> Path:
    safe_status = status.lower().replace("_", "-")
    name = f"{int(state['round']):02d}-{safe_status}-{role}.md"
    return run_dir(root, state) / "prompts" / name


def next_actor_for(state: dict[str, Any]) -> str | None:
    status = state["status"]
    if status in REVIEW_READY_STATUSES:
        return "reviewer"
    if status in IMPLEMENTER_TURN_STATUSES:
        return "implementer"
    return None


def playbook_index(root: Path) -> str:
    """Index tracked playbooks as the reviewer reads them in this checkout."""
    directory = root / "agent_playbook"
    if directory.is_symlink() or not directory.is_dir():
        return ""
    heading = re.compile(r'^(?:#{1,6}\s|<a id=")')
    sections = {}
    for name in run_git(["ls-files", "-z", "--", "agent_playbook/*.md"], cwd=root).split("\0"):
        if not re.fullmatch(r"agent_playbook/[A-Za-z0-9_-]+\.md", name):
            continue
        path = root / name
        if path.is_symlink() or not path.is_file():
            continue
        source = path.read_bytes().decode("utf-8").split("\n")
        sections[name] = [
            f"{i + 1} {line.rstrip()}" for i, line in unfenced_lines(source) if heading.match(line)
        ]
    if not sections:
        return ""
    contents = ["Index line ranges by playbook. Numbered entries below each path refer to source lines."]
    entries = []
    for name, lines in sections.items():
        start = len(sections) + len(entries) + 2
        entries.extend([name, *lines])
        contents.append(f"{start}-{start + len(lines)} {name}")
    return "\n".join(contents + entries) + "\n"


def reviewer_inspection_guidance(root: Path, project: str) -> str:
    command = script_command(root)
    return (
        "When a review handoff links a packet index, use it to locate evidence in the original packet. "
        "If a heading or hunk header differs at its listed line, ignore the index and use the packet and committed range. "
        "For shared headings and anchors, first use native Read on the playbook index linked "
        "in the review prompt. Its first page gives ranges for each playbook. Read the routed "
        "playbooks themselves, even if the index is missing or stale. "
        "Use native Read with offset and limit when available. Read disjoint ranges separately "
        "for callers, tables, ledger rows and diff hunks. Look up several literal symbols in one "
        "find-project-symbols call, then read around the returned line numbers. Use review-git "
        "for committed changes. Avoid shell loops, pipelines and computed ranges for these reads. "
        "If an independent calculation or other necessary check needs permission, ask the owner "
        "and wait. Never skip a check to reduce requests.\n\n"
        f"{review_git_guidance(root, project)}\n\n"
        "During review and re-review, use these standalone commands for expression searches "
        "and ROM inspection before reaching for shell tools. "
        f"Use `{command} review-search {project} projects/{project}/asm/<file>.asm 'PATTERN'` "
        "for a single-quoted ripgrep expression in one committed project text file, including docs and CSV. "
        f"For closed inventory rows use `{command} review-search {project} "
        f"projects/{project}/docs/reverse_engineering/inventory/deferrals.csv ',closed$'`. "
        "If next_line is set, append that number after the pattern to continue. "
        f"Use `{command} review-rom {project} OFFSET LENGTH` for a hex dump from the configured "
        "reference ROM. Count from file byte zero including the header. Use decimal or 0x values, "
        "1–512 bytes per call. Both require the current review head.\n\n"
        "For the pass 1 analogue, use the following before requesting shell searches or a comparison script. "
        f"`{command} review-analogue {project} search 'PATTERN'` searches its committed assembly "
        "with the same expression and next_line rules. "
        f"`{command} review-analogue {project} compare OFFSET LENGTH [OFFSET LENGTH ...]` "
        "finds exact active PRG spans in the analogue PRG. Use file offsets including header and trainer, "
        "in decimal or 0x. Supply 1–32 pairs, 1–512 bytes each, at most 4096 bytes total. "
        "Check truncated before claiming uniqueness. Verify the readers in both projects before naming shared data. "
        "Independent calculations outside these commands still need the usual approval.\n\n"
        f"Keep all reviewer scratch files under `projects/{project}/tmp/`, including "
        "drafts, extracts, notes, and temporary scripts. Use native file-writing/editing tools to create "
        "or update scratch files from the outset. File-edit grants do not authorize shell "
        "writes: redirection (`>`), `mkdir`, `cp`, and `mv` may still require approval even "
        "inside that directory. Request approval for necessary shell operations; do not "
        "broaden permissions or switch tools to evade a refusal."
    )


def render_prompt(root: Path, state: dict[str, Any], role: str, *, index: str | None = None,
                  playbooks: str | None = None) -> str:
    range_text = f"{state['review_base']}..{state['review_head']}"
    packet = state.get("packet") or "(packet missing)"
    run_id = state["run_id"]
    status = state["status"]
    command = script_command(root)
    if role == "reviewer":
        review_file = f".agents/runs/{run_id}/review-{int(state['round']):02d}.md"
        draft = f"projects/{state['project']}/tmp/review-{run_id}-{int(state['round']):02d}.md"
        command_hint = (
            f"{command} import-artifact --kind review --source {draft}\n"
            f"{command} approve --review {review_file}\n"
            f"{command} request-changes --review {review_file}"
        )
        body = [
            "# Agent Review Turn",
            "",
            f"Status: {status}",
            f"Run: {run_id}",
            f"Range: {range_text}",
            f"Packet: {packet}",
            *([f"Packet index: {index} (one-based packet lines for navigation only)"] if index else []),
            *([f"Playbook index: {playbooks} (one-based lines for navigation only)"] if playbooks else []),
            f"Implementation note: {state.get('implementation_note') or '(none)'}",
            "",
            "Before reviewing, read `AGENTS.md` and follow the",
            "`Review a committed project pass` row in its Mandatory Routing Table.",
            "Load additional routed playbooks when the changed files or subsystem require them.",
            "",
            reviewer_inspection_guidance(root, state["project"]),
            "",
            "Review the packet and repository read-only. Before resuming, read any",
            f"existing draft at `{draft}` and imported checkpoint at `{review_file}`.",
            "Confirm which work covers this exact reviewed head before continuing.",
            "Inspect the packet's head, verification mode, gate results and source evidence.",
            "You may rely on successful packet gates for this head when the evidence covers",
            "the claim; identify that reliance rather than claiming an independent rerun.",
            "Rerun checks needed to resolve missing, stale, contradictory or insufficient",
            "evidence, and any checks specifically required by the review route or user.",
            "Record inspected evidence, checks rerun with results, supplied evidence relied",
            "upon, and checks skipped with reasons in the submitted review, not only chat.",
            "Packet admission does not establish semantic correctness or review completeness.",
            "",
            "## Unfinished review",
            "",
            "If required review work remains, save a checkpoint in the draft without a",
            "verdict or gold approval marker. Include the exact reviewed head, work completed,",
            "evidence relied upon, unchecked work, next steps and any operator-defined pass limit.",
            "Import the checkpoint with this command, then end your turn:",
            "",
            "```sh",
            f"{command} import-artifact --kind review --source {draft}",
            "```",
            "",
            f"Leave `{status}` pending with reviewer ownership. Do not run approve or",
            "request-changes to pause. A usage-limit warning alone decides neither verdict.",
            "",
            "## Completed review",
            "",
            f"When required review work is complete, update `{draft}` with",
            "`Verdict: APPROVED` or `Verdict: CHANGES_REQUESTED` and the evidence disclosures above.",
            "Include `## Reference Coverage`: assess the packet's reference scope against",
            "MANUAL_TERMS.md, the crosswalk, supplied sources, and code evidence. Check",
            "newly answerable identities and shared handlers; explain remaining gaps.",
            "Justified WIP gaps may pass; an infrastructure-only pass explains why none apply.",
            LEARNING_CANDIDATE_GUIDANCE,
            "Import the draft, then run exactly one of approve or request-changes:",
            "",
            "```sh",
            command_hint,
            "```",
            "",
        ]
    else:
        if status == "APPROVED":
            body = [
                "# Agent Review Approved",
                "",
                f"Run: {run_id}",
                f"Range: {range_text}",
                f"Review: {state.get('last_review')}",
                "",
                "The reviewed range is approved. A new pass may start only within the",
                "user's authorized scope and pass limit; stop if that limit is reached.",
                "After archiving, commit the review archive and any process-friction",
                "learning candidates before starting the next handoff.",
                "",
            ]
        elif status == "REVIEW_ROUNDS_EXHAUSTED":
            body = [
                "# Agent Review Rounds Exhausted",
                "",
                f"Run: {run_id}",
                f"Range: {range_text}",
                f"Round cap: {state.get('max_rounds')}",
                "",
                "Stop the unattended loop and request a human override.",
                "",
            ]
        else:
            response_file = f".agents/runs/{run_id}/response-{int(state['round']):02d}.md"
            draft = f"projects/{state['project']}/tmp/response-{run_id}-{int(state['round']):02d}.md"
            body = [
                "# Agent Review Changes Requested",
                "",
                f"Run: {run_id}",
                f"Range: {range_text}",
                f"Review: {state.get('last_review')}",
                "",
                "Fix or dispute each finding. Commit implementation fixes, write",
                f"`{draft}`. {LEARNING_CANDIDATE_GUIDANCE}",
                "Then run:",
                "",
                "```sh",
                f"{command} import-artifact --kind response --source {draft}",
                f"{command} reready \\",
                f"  --response {response_file} \\",
                "  --head HEAD \\",
                "  --generate-packet",
                "```",
                "",
            ]
    if state.get("gold"):
        if role == "reviewer":
            body.extend([
                "## Final Gold-Standard Review",
                "",
                "Assess the WHOLE project against every item in",
                "`agent_playbook/QUALITY_REVIEW.md#gold-standard-assessment` and its",
                "linked audits in REVIEW_AUDITS.md, not just this pass's diff.",
                "Include a `## Gold-Standard Assessment` section with evidence and",
                "a disposition for each checklist item. Green gates alone do not prove gold.",
                "Also include `## Reference Coverage` using the Sources, Inventory, Mappings,",
                "and Gaps fields in QUALITY_REVIEW.md#reference-coverage. Each field needs",
                "committed Markdown evidence links, including a no-gaps conclusion. Unresolved gameplay",
                "identities block gold. Record `Reference coverage: COMPLETE`, or",
                "`Reference coverage: EXPLICIT MANUAL WAIVER` with a linked Waiver field.",
                "If the assessment is unfinished, use the unfinished-review path above.",
                "For a completed assessment, write the exact line `Gold assessment: APPROVED`",
                "only if the entire checklist is satisfied. Otherwise request changes or identify",
                "the user input needed; runtime blockers are not completion.",
                "The approve command runs strict project-ci at this clean review head",
                "and refuses approval if it fails. Inspect that log and request changes",
                "on failure; do not report approval when the command fails.",
                "",
            ])
        elif status == "APPROVED":
            body = [
                "# Gold-Standard Review Approved",
                "",
                f"Run: {run_id}",
                f"Reviewed head: {state['review_head']}",
                f"Review: {state.get('last_review')}",
                f"Strict CI evidence: {state.get('gold_ci', {}).get('log')}",
                "",
                "Archive this review and commit the archive and friction entries.",
                "If already archived, verify the archive is committed. Then stop",
                "the pass cycle and report GOLD STANDARD APPROVED with the archive",
                "path and reviewed head. Do not start another pass or push projects.",
                "",
            ]
    if role == "implementer" and status == "APPROVED":
        body.extend(["```sh", f"{command} archive --pass-id <reviewed-pass-id>", "```", ""])
    observations = [path for path in observation_paths(root, state) if path.is_file()]
    if observations:
        body.extend([
            "## Coordinator observations", "",
            "Read these observations in order before reporting operational friction or archiving:", "",
            *(f"- `{rel(root, path)}`" for path in observations), "",
            "Reconcile them with the submitted reports; preserve disagreements and evidence limits. "
            "Launcher settings describe the requested mode, not proof of the mode used throughout "
            "the run. These observations do not change turn ownership or the review verdict.", "",
        ])
    body.extend([
        "Preserve any operator-defined pass limit from the task and handoff instructions",
        "in the review or response. No command enforces a pass count; max_rounds limits",
        "review rounds only. Approval does not authorize work beyond the user's limit.",
        "After approval, record later discoveries as dated amendments in existing",
        "review/evidence artifacts, citing the original record and supporting revision",
        "under agent_playbook/DOCUMENTATION.md#historical-records. Preserve the original",
        "review and archived verdict. Restarting does not reopen an approved review.",
        "",
        "When using the scoped pass-cycle profile, follow `.agents/permissions/commands.md` "
        "and verify it names this project; otherwise follow the launcher's permission mode.",
        checkout_status_guidance(root),
        project_operations_guidance(root, state["project"]),
        "Run handoff commands exactly as shown, as separate commands without",
        "shell redirection, environment assignments, or compound scripts.",
        "The command's stdout and generated artifacts provide the handoff result.",
    ])
    return "\n".join(body)


def write_prompt(root: Path, state: dict[str, Any], role: str, *, packet: bytes | None = None) -> str:
    path = prompt_path_for(root, state, role, state["status"])
    path.parent.mkdir(parents=True, exist_ok=True)
    index = None
    playbooks = None
    if packet is not None:
        target = path.with_suffix(".index.txt")
        guide = path.with_suffix(".playbooks.txt")
        packet_path = resolve_path(root, state["packet"])
        if any(output.exists() and output.samefile(packet_path) for output in (path, target, guide)):
            raise UserError("packet path conflicts with the reviewer prompt or index")
        contents = playbook_index(root)
        atomic_write(target, packet_evidence.read_index(packet))
        index = rel(root, target)
        if contents:
            atomic_write(guide, contents)
            playbooks = rel(root, guide)
    path.write_text(render_prompt(root, state, role, index=index, playbooks=playbooks))
    state.setdefault("prompts", {})[role] = rel(root, path)
    return state["prompts"][role]


def ensure_packet(root: Path, state: dict[str, Any], args: argparse.Namespace) -> bytes:
    if state.get("gold"):
        if state.get("allow_unresolved_lxxxx"):
            raise UserError("gold review requires strict verification")
        if getattr(args, "packet", None) or not getattr(args, "generate_packet", False):
            raise UserError("gold review requires --generate-packet, without --packet")
    if getattr(args, "packet", None):
        state["packet"] = require_file(root, args.packet, "packet")
        return validate_packet(root, state["packet"], state["review_head"], state.get("project"))
    if not getattr(args, "generate_packet", False):
        packet = state.get("packet")
        if packet and resolve_path(root, packet).exists():
            return validate_packet(root, packet, state["review_head"], state.get("project"))
        raise UserError("packet is missing; pass --packet or --generate-packet")

    project = state.get("project")
    if not project:
        raise UserError("--generate-packet requires a project in state")
    packet_path = run_dir(root, state) / f"packet-round-{int(state['round']):02d}.md"
    packet_path.parent.mkdir(parents=True, exist_ok=True)
    generate_packet(root, state, packet_path)
    state["packet"] = rel(root, packet_path)
    try:
        return validate_packet(root, state["packet"], state["review_head"], project)
    except UserError:
        if not state.get("gold") and not state.get("allow_unresolved_lxxxx") and packet_verify_gate_failed_on_lxxxx(
            root, state["packet"]
        ):
            print(
                "info: strict packet verify failed on unresolved LXXXX labels; "
                "regenerating with ALLOW_UNRESOLVED_LXXXX=1",
                file=sys.stderr,
            )
            state["allow_unresolved_lxxxx"] = True
            generate_packet(root, state, packet_path)
            return validate_packet(root, state["packet"], state["review_head"], project)
        raise


def strict_environment() -> dict[str, str]:
    env = os.environ.copy()
    # Parent make invocations can export relaxed verification or dry-run flags.
    for key in ("ALLOW_UNRESOLVED_LXXXX", "MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES"):
        env.pop(key, None)
    return env


def generate_packet(root: Path, state: dict[str, Any], packet_path: Path) -> None:
    cmd = [
        "make",
        "project-pass-review-packet",
        f"PROJECT={state['project']}",
        f"BASE={state['review_base']}",
        f"HEAD={state['review_head']}",
        f"OUT={rel(root, packet_path)}",
    ]
    if state.get("allow_unresolved_lxxxx"):
        cmd.append("ALLOW_UNRESOLVED_LXXXX=1")
    result = subprocess.run(
        cmd, cwd=root, env=strict_environment() if state.get("gold") else os.environ.copy(), text=True,
    )
    if result.returncode != 0:
        raise UserError(f"packet generation failed with exit {result.returncode}")


def initial_state(
    root: Path,
    *,
    project: str,
    base: str,
    head: str,
    run_id: str,
    max_rounds: int,
    reviewer: str,
    implementer: str,
    allow_process_range: bool,
    allow_unresolved_lxxxx: bool,
) -> dict[str, Any]:
    if not RUN_ID_RE.fullmatch(run_id):
        raise UserError("run id may contain only letters, digits, dot, underscore, and dash")
    if not PROJECT_RE.fullmatch(project):
        raise UserError("project may contain only letters, digits, underscore, and dash")
    if state_path(root).exists():
        previous = read_state(root)
        if previous["status"] != "APPROVED":
            raise UserError(
                f"unfinished review {previous['run_id']} for {previous.get('project')} "
                f"({previous['status']}); state and artifacts were left untouched. "
                "Resume with ready if IMPLEMENTING, reready if CHANGES_REQUESTED, "
                "or wait for the reviewer. Exhausted rounds require user input."
            )
    base_sha = git_commit(base, root)
    head_sha = git_commit(head, root)
    if not allow_process_range:
        ensure_project_pass_range(root, base_sha, head_sha)

    ensure_runtime_excludes(root)
    branch = run_git(["rev-parse", "--abbrev-ref", "HEAD"], cwd=root).strip()
    run_path = root / ".agents" / "runs" / run_id
    (run_path / "prompts").mkdir(parents=True, exist_ok=True)
    (run_path / "workers").mkdir(parents=True, exist_ok=True)

    return {
        "protocol_version": 1,
        "status": "IMPLEMENTING",
        "project": project,
        "branch": branch,
        "review_base": base_sha,
        "review_head": head_sha,
        "implementation_commit": head_sha,
        "round": 1,
        "max_rounds": max_rounds,
        "review_agent": reviewer,
        "implementation_agent": implementer,
        "run_id": run_id,
        "packet": None,
        "implementation_note": None,
        "last_review": None,
        "last_response": None,
        "prompts": {},
        "allow_unresolved_lxxxx": allow_unresolved_lxxxx,
    }


def command_init(args: argparse.Namespace) -> int:
    root = repo_root()
    state = initial_state(
        root,
        project=args.project,
        base=args.base,
        head=args.head,
        run_id=args.run_id,
        max_rounds=args.max_rounds,
        reviewer=args.reviewer,
        implementer=args.implementer,
        allow_process_range=args.allow_process_range,
        allow_unresolved_lxxxx=bool(args.allow_unresolved_lxxxx),
    )
    write_state(root, state)
    print(
        f"initialized {args.run_id} for "
        f"{state['review_base'][:10]}..{state['review_head'][:10]}"
    )
    return 0


def render_implementation_note(
    root: Path, state: dict[str, Any], pass_id: str, learning: str
) -> str:
    commit_log = run_git(
        [
            "log",
            "--oneline",
            "--reverse",
            f"{state['review_base']}..{state['review_head']}",
        ],
        cwd=root,
    ).strip()
    lines = [
        f"Implemented {state['project']} pass {pass_id}.",
        "",
        f"Reviewed range: {state['review_base']}..{state['review_head']}",
        "",
        "Commits:",
    ]
    if commit_log:
        lines.extend(f"- {line}" for line in commit_log.splitlines())
    else:
        lines.append("- (no commits in range)")
    lines.extend(
        [
            "",
            "Review packet is authoritative. This note was generated by",
            "`agent_review.py start-pass` to avoid manual handoff setup drift.",
            "",
            "## Reference Scope",
            "",
            "Unversioned planning context; verify against the committed range:",
            "",
            planning_scope(root / "projects" / state["project"] / "docs/reverse_engineering",
                           state["project"], pass_id),
            "",
            "## Learning Candidates",
            "",
            learning.strip() or "_None._",
            "",
        ]
    )
    return "\n".join(lines)


def command_start_pass(args: argparse.Namespace) -> int:
    root = repo_root()
    if not PASS_ID_RE.fullmatch(args.pass_id):
        raise UserError("pass id must be numeric")
    if args.gold and args.allow_unresolved_lxxxx:
        raise UserError("--gold cannot allow unresolved LXXXX labels")
    review_base = args.base
    if review_base is None:
        review_base = "HEAD~2" if int(args.pass_id) == 0 else "HEAD~1"
    run_id = args.run_id or f"{args.project}-pass-{args.pass_id}"
    state = initial_state(
        root,
        project=args.project,
        base=review_base,
        head=args.head,
        run_id=run_id,
        max_rounds=args.max_rounds,
        reviewer=args.reviewer,
        implementer=args.implementer,
        allow_process_range=args.allow_process_range,
        allow_unresolved_lxxxx=bool(args.allow_unresolved_lxxxx),
    )

    state["gold"] = args.gold
    ensure_clean_tracked(root)
    ensure_head(root, state["review_head"])
    note_path = run_dir(root, state) / "implementation.md"
    note_path.write_text(
        render_implementation_note(root, state, args.pass_id, args.learning),
        encoding="utf-8",
    )
    print(f"implementation note: {rel(root, note_path)}")
    write_state(root, state)

    ready_args = argparse.Namespace(
        note=rel(root, note_path),
        packet=None,
        generate_packet=True,
    )
    command_ready(ready_args)
    return command_status(argparse.Namespace(json=False))


def command_ready(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if state["status"] != "IMPLEMENTING":
        raise UserError(f"ready requires IMPLEMENTING, got {state['status']}")
    ensure_clean_tracked(root)
    if getattr(args, "head", None) is not None:
        head_sha = git_commit(args.head, root)
        ensure_head(root, head_sha)
        if head_sha != state["review_head"]:
            if not args.packet and not args.generate_packet:
                raise UserError("ready --head requires --packet or --generate-packet for the updated head")
            ancestor = subprocess.run(
                ["git", "merge-base", "--is-ancestor", state["review_head"], head_sha], cwd=root,
            )
            if ancestor.returncode != 0:
                raise UserError("updated head must descend from the saved review head")
            ensure_project_pass_range(root, state["review_base"], head_sha)
            state["review_head"] = head_sha
            state["implementation_commit"] = head_sha
    ensure_head(root, state["review_head"])
    state["implementation_note"] = require_file(root, args.note, "implementation note")
    packet = ensure_packet(root, state, args)
    ensure_clean_tracked(root)
    ensure_head(root, state["review_head"])
    state["status"] = "READY_FOR_REVIEW"
    write_prompt(root, state, "reviewer", packet=packet)
    write_state(root, state)
    print(f"READY_FOR_REVIEW {state['run_id']} round {state['round']}")
    return 0


def command_request_changes(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if state["status"] not in REVIEW_READY_STATUSES:
        raise UserError(f"request-changes requires review-ready state, got {state['status']}")
    review = require_file(root, args.review, "review file")
    verdict_in_file(root, review, "CHANGES_REQUESTED")
    state["last_review"] = review
    state["status"] = "CHANGES_REQUESTED"
    write_prompt(root, state, "implementer")
    write_state(root, state)
    print(f"CHANGES_REQUESTED {state['run_id']} round {state['round']}")
    return 0


def command_approve(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if state["status"] not in REVIEW_READY_STATUSES:
        raise UserError(f"approve requires review-ready state, got {state['status']}")
    review = require_file(root, args.review, "review file")
    verdict_in_file(root, review, "APPROVED")
    if state.get("gold"):
        text = resolve_path(root, review).read_text()
        if not re.search(r"(?m)^Gold assessment: APPROVED\s*$", text):
            raise UserError("gold review must contain 'Gold assessment: APPROVED'")
        if not re.search(r"(?m)^## Gold-Standard Assessment\s*$", text):
            raise UserError("gold review must include a '## Gold-Standard Assessment' section")
        try:
            validate_gold_assessment(text, root, state["review_head"], state["project"])
        except packet_evidence.PacketError as exc:
            raise UserError(str(exc)) from exc
        ensure_clean_tracked(root)
        ensure_head(root, state["review_head"])
        log = run_dir(root, state) / f"gold-ci-round-{int(state['round']):02d}.log"
        cmd = ["make", "project-ci", f"PROJECT={state['project']}"]
        print(f"Running strict project-ci; output: {rel(root, log)}", flush=True)
        with log.open("w") as output:
            result = subprocess.run(cmd, cwd=root, env=strict_environment(), stdout=output, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            raise UserError(f"gold approval blocked: project-ci exited {result.returncode}; see {rel(root, log)}")
        ensure_clean_tracked(root)
        ensure_head(root, state["review_head"])
        state["gold_ci"] = {
            "head": state["review_head"], "command": shlex.join(cmd),
            "exit_status": result.returncode, "log": rel(root, log),
        }
    state["last_review"] = review
    state["status"] = "APPROVED"
    write_prompt(root, state, "implementer")
    write_state(root, state)
    print(f"APPROVED {state['run_id']} round {state['round']}")
    return 0


def command_reready(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if state["status"] != "CHANGES_REQUESTED":
        raise UserError(f"reready requires CHANGES_REQUESTED, got {state['status']}")
    ensure_clean_tracked(root)
    response = require_file(root, args.response, "response file")
    head_sha = git_commit(args.head, root)
    ensure_head(root, head_sha)
    ensure_project_pass_range(root, state["review_base"], head_sha)
    state["last_response"] = response
    next_round = int(state["round"]) + 1
    if next_round > int(state["max_rounds"]):
        state["round"] = next_round
        state["review_head"] = head_sha
        state["implementation_commit"] = head_sha
        state["status"] = "REVIEW_ROUNDS_EXHAUSTED"
        write_prompt(root, state, "implementer")
        write_state(root, state)
        print("review rounds exhausted", file=sys.stderr)
        return 1

    state["round"] = next_round
    state["review_head"] = head_sha
    state["implementation_commit"] = head_sha
    if not args.packet and not args.generate_packet:
        raise UserError("reready requires --packet or --generate-packet for the updated head")
    packet = ensure_packet(root, state, args)
    state["status"] = "READY_FOR_REREVIEW"
    write_prompt(root, state, "reviewer", packet=packet)
    write_state(root, state)
    print(f"READY_FOR_REREVIEW {state['run_id']} round {state['round']}")
    return 0


def command_import_artifact(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    observation = args.kind == "observation"
    if observation and args.run_id != state["run_id"]:
        raise UserError("observation requires --run-id matching the current run")
    if not observation and args.run_id is not None:
        raise UserError("--run-id is only used when importing an observation")
    allowed = (VALID_STATUSES if observation else
               REVIEW_READY_STATUSES if args.kind == "review" else {"CHANGES_REQUESTED"})
    if state["status"] not in allowed:
        raise UserError(f"cannot import {args.kind} in {state['status']}")
    if not state.get("project"):
        raise UserError("artifact import requires a project review")
    draft_root = root / "projects" / state["project"] / "tmp"
    if draft_root.resolve() != draft_root:
        raise UserError("project draft directory must not use symlinks")
    source = resolve_path(root, args.source)
    ensure_repo_contained(root, source, "draft")
    ensure_repo_contained(draft_root, source, "draft")
    if source.suffix != ".md" or not source.is_file():
        raise UserError("draft must be an existing Markdown file in the project's tmp directory")
    text = source.read_text()
    if not text.strip():
        raise UserError("draft is empty")
    if observation:
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        existing = observation_paths(root, state)
        for path in existing:
            if path.resolve() != path:
                raise UserError("artifact destination must not use symlinks")
            if not path.is_file():
                raise UserError("observation artifact must be a regular file")
            saved = path.read_text()
            if saved == text:
                print(f"Imported observation: {rel(root, path)}")
                return 0
            if path.name.endswith(f"-{digest}.md"):
                raise UserError("existing observation differs; preserve it and investigate")
        sequence = max((observation_sequence(path) for path in existing), default=0) + 1
        name = f"observation-{sequence:02d}-{digest}.md"
    else:
        name = f"{args.kind}-{int(state['round']):02d}.md"
    destination = run_dir(root, state) / name
    if destination.resolve() != destination:
        raise UserError("artifact destination must not use symlinks")
    ensure_repo_contained(root, destination, "artifact")
    ensure_repo_contained(root / ".agents" / "runs", destination, "artifact")
    if observation and destination.exists():
        if destination.read_text() != text:
            raise UserError("existing observation differs; preserve it and investigate")
    else:
        atomic_write(destination, text)
    print(f"Imported {args.kind}: {rel(root, destination)}")
    return 0


def commit_signing_preference(root: Path) -> bool | None:
    # GIT_CONFIG redirects only 'git config'. Match the sources used by 'git commit'.
    env = os.environ.copy()
    env.pop("GIT_CONFIG", None)
    result = subprocess.run(
        ["git", "config", "--type=bool", "--default=false", "--get", "commit.gpgSign"],
        cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    )
    if result.returncode:
        return None
    return {b"true": True, b"false": False}.get(result.stdout.strip())


def command_checkout_status(args: argparse.Namespace) -> int:
    # main already validated --repo and changed to that checkout's root.
    root = Path.cwd() if args.repo is not None else repo_root()
    output = run_git([
        "--no-optional-locks", "status", "--porcelain=v2", "--branch",
        "--untracked-files=normal",
    ], cwd=root)
    headers = {}
    changes = []
    for line in output.splitlines():
        if line.startswith("# "):
            key, value = line[2:].split(" ", 1)
            headers[key] = value
        else:
            changes.append(line)
    branch = headers["branch.head"]
    head = headers["branch.oid"]
    print(json.dumps({
        "root": str(root),
        "branch": None if branch == "(detached)" else branch,
        "head": None if head == "(initial)" else head,
        "changes": changes,
        "commit_gpg_sign": commit_signing_preference(root),
    }, indent=2))
    return 0


def command_status(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if args.json:
        print(json.dumps(state, indent=2, sort_keys=True))
    else:
        actor = next_actor_for(state) or "none"
        print(f"status: {state['status']}")
        print(f"run_id: {state['run_id']}")
        print(f"round: {state['round']} / {state['max_rounds']}")
        print(f"range: {state['review_base']}..{state['review_head']}")
        print(f"next_actor: {actor}")
        if actor in state.get("prompts", {}):
            print(f"prompt: {state['prompts'][actor]}")
    return 0


def notify_token(state: dict[str, Any], role: str) -> str:
    token = "|".join(
        str(state.get(key) or "")
        for key in ("status", "round", "review_head", "last_review", "last_response")
    ) + f"|{role}"
    if "structured_review" in state:
        token += "|" + state["structured_review"]["pass_head"]
    return token


def run_notify(root: Path, args: argparse.Namespace, state: dict[str, Any], role: str, prompt: str) -> None:
    if not args.notify:
        print(resolve_path(root, prompt).read_text())
        return
    env = os.environ.copy()
    env.update(
        {
            "AGENT_REVIEW_ROLE": role,
            "AGENT_REVIEW_STATUS": state["status"],
            "AGENT_REVIEW_RUN_ID": state["run_id"],
            "AGENT_REVIEW_PROMPT_FILE": str(resolve_path(root, prompt)),
            "AGENT_REVIEW_NOTIFICATION_TOKEN": notify_token(state, role),
        }
    )
    result = subprocess.run(
        [args.notify, role, state["status"], str(resolve_path(root, prompt))],
        cwd=root,
        env=env,
        text=True,
    )
    if result.returncode != 0:
        raise UserError(f"notify command failed with exit {result.returncode}")


def observation_sequence(path: Path) -> int:
    match = re.fullmatch(r"observation-(\d+)-[0-9a-f]{64}\.md", path.name)
    # Legacy hash-only notes predate sequenced imports; their chronology is unknown.
    return int(match[1]) if match else 0


def observation_paths(root: Path, state: dict[str, Any]) -> list[Path]:
    return sorted(run_dir(root, state).glob("observation-*.md"),
                  key=lambda path: (observation_sequence(path), path.name))


def read_run_artifacts(root: Path, state: dict[str, Any], pattern: str) -> list[tuple[str, str]]:
    artifacts: list[tuple[str, str]] = []
    paths = (observation_paths(root, state) if pattern == "observation-*.md"
             else sorted(run_dir(root, state).glob(pattern)))
    for path in paths:
        if path.is_file():
            artifacts.append((rel(root, path), path.read_text().rstrip()))
    return artifacts


def learning_sections(text: str) -> list[tuple[str, str]]:
    lines = text.splitlines()
    structural = {index for index, _ in structural_lines(text)}
    sections: list[tuple[str, str]] = []
    i = 0
    while i < len(lines):
        match = LEARNING_HEADING_RE.match(lines[i].strip()) if i in structural else None
        if not match:
            i += 1
            continue
        level = len(match.group(1))
        body_start = i + 1
        body_end = body_start
        while body_end < len(lines):
            heading = re.match(r"^(#{1,6})\s+\S", lines[body_end].strip()) if body_end in structural else None
            if heading and len(heading.group(1)) <= level:
                break
            body_end += 1
        body = "\n".join(lines[body_start:body_end]).strip()
        sections.append((match.group(1), body))
        i = body_end
    return sections


def learning_section_body(text: str) -> str | None:
    bodies = [body for _, body in learning_sections(text) if not learning_body_is_empty(body)]
    if not bodies:
        return None
    return "\n\n".join(bodies)


def learning_body_is_empty(body: str) -> bool:
    return empty_candidate(body)


def learning_artifacts(root: Path, state: dict[str, Any]) -> list[tuple[str, str]]:
    artifacts: list[tuple[str, str]] = []
    note = state.get("implementation_note")
    if note:
        note_path = resolve_path(root, note)
        if note_path.exists():
            artifacts.append((rel(root, note_path), note_path.read_text().rstrip()))
    artifacts.extend(read_run_artifacts(root, state, "review-*.md"))
    artifacts.extend(read_run_artifacts(root, state, "response-*.md"))
    artifacts.extend(read_run_artifacts(root, state, "observation-*.md"))
    return artifacts


def collected_learning_candidates(root: Path, state: dict[str, Any], *, artifacts=None) -> list[tuple[str, str]]:
    candidates: list[tuple[str, str]] = []
    for source, text in learning_artifacts(root, state) if artifacts is None else artifacts:
        body = learning_section_body(text)
        if body:
            candidates.append((source, body))
    return candidates


def render_learning_block(
    state: dict[str, Any],
    pass_id: str,
    archive_path: str,
    candidates: list[tuple[str, str]],
) -> str:
    start, end = learning_block_markers(state, pass_id)
    lines = [
        start,
        f"### Pass {pass_id} - {state['run_id']}",
        "",
        f"Archive: `{archive_path}`",
        f"Review-time head: `{state['review_head']}`",
        "",
        "Raw learning candidates captured from agent-review artifacts. Triage",
        "through process review before promoting them to playbooks or scripts.",
        "",
    ]
    for source, body in candidates:
        lines.extend([f"#### {Path(source).name}", "", f"Source: `{source}`", "", body, ""])
    lines.append(end)
    return "\n".join(lines).rstrip() + "\n"


def learning_block_markers(state: dict[str, Any], pass_id: str) -> tuple[str, str]:
    key = f"{state['run_id']}:pass-{pass_id}"
    return (
        f"<!-- agent-review-learning:{key}:start -->",
        f"<!-- agent-review-learning:{key}:end -->",
    )


def upsert_learning_block(document: str, state: dict[str, Any], pass_id: str, block: str) -> str:
    start, _ = learning_block_markers(state, pass_id)
    sections = list(queue_sections(document))
    queue_candidates(document, "PROCESS_FRICTION.md")
    if any(existing is not None and text.startswith(start + "\n") for existing, text in sections):
        return "".join(
            block if existing is not None and text.startswith(start + "\n") else text
            for existing, text in sections
        ).rstrip() + "\n"
    if "## Agent Review Learning Candidates" not in document:
        document = document.rstrip() + "\n\n## Agent Review Learning Candidates\n\n"
        document += (
            "Raw candidates captured during agent-review handoffs. They are not "
            "playbook rules until triaged through process review.\n"
        )
    return document.rstrip() + "\n\n" + block


def update_process_friction(
    root: Path, state: dict[str, Any], pass_id: str, archive_path: str, *, artifacts=None
) -> str | None:
    candidates = collected_learning_candidates(root, state, artifacts=artifacts)
    if not candidates:
        return None
    try:
        receipts = read_receipts(root, state.get("project", ""))
        candidates = [
            (source, remaining)
            for source, body in candidates
            if (remaining := untriaged_body(body, receipts))
        ]
    except FrictionError as exc:
        raise UserError(str(exc)) from exc
    if not candidates:
        return None
    out_path = ensure_repo_contained(
        root, project_process_friction_path(root, state), "process friction output"
    )
    if out_path.exists():
        document = out_path.read_text()
    else:
        document = (
            "# Process Friction\n\n"
            "Durable queue of process, harness, and tooling learning candidates.\n"
            "Entries are raw observations until triaged through process review.\n"
        )
    block = render_learning_block(state, pass_id, archive_path, candidates)
    try:
        updated = upsert_learning_block(document, state, pass_id, block)
        queue_candidates(updated, rel(root, out_path))
    except FrictionError as exc:
        raise UserError(str(exc)) from exc
    atomic_write(out_path, updated)
    return rel(root, out_path)


def render_archive(state: dict[str, Any], pass_id: str, archive_path: str) -> str:
    root = repo_root()
    reviews = read_run_artifacts(root, state, "review-*.md")
    responses = read_run_artifacts(root, state, "response-*.md")
    if not reviews:
        raise UserError("archive requires at least one review artifact")

    lines = [
        f"# Pass {pass_id} External Review",
        "",
        f"Pass: `{pass_id}`",
        f"Project: `{state['project']}`",
        f"Reviewed scorecard row: pass `{pass_id}`",
        f"Archive path: `{archive_path}`",
        f"Run: `{state['run_id']}`",
        f"Final status: `{state['status']}`",
        f"Review-time range: `{state['review_base']}..{state['review_head']}`",
        f"Review-time head: `{state['review_head']}`",
        f"Rounds: `{state['round']} / {state['max_rounds']}`",
        "",
        "Review-time SHAs are provenance, not the durable key; routine project",
        "rebases may orphan them. Use the project, pass id, scorecard row, and",
        "archive path above to identify the reviewed pass after history rewrites.",
        "",
        "Packets, prompts, worker state, and notification markers are intentionally",
        "not archived here; regenerate packets from the review-time range only while",
        "those SHAs remain reachable.",
        "",
    ]
    if state.get("gold"):
        evidence = state["gold_ci"]
        lines.extend([
            "## Gold Completion Evidence", "",
            f"Strict CI: `{evidence['command']}` (exit `{evidence['exit_status']}`)",
            f"Verified head: `{evidence['head']}`", "",
            "The final reviewer assessment below covers the whole project.", "",
        ])
    lines.extend(["## Review Artifacts", ""])
    for source, text in reviews:
        lines.extend([f"### {Path(source).name}", "", f"Source: `{source}`", "", text, ""])

    lines.extend(["## Implementer Responses", ""])
    if responses:
        for source, text in responses:
            lines.extend([f"### {Path(source).name}", "", f"Source: `{source}`", "", text, ""])
    else:
        lines.extend(["_None._", ""])

    observations = read_run_artifacts(root, state, "observation-*.md")
    if observations:
        lines.extend([
            "## Coordinator Observations", "",
            "These evidence notes supplement the original reports without changing their",
            "verdicts. Their stated limits apply; unobserved interventions remain unknown.", "",
        ])
        for source, text in observations:
            lines.extend([f"### {Path(source).name}", "", f"Source: `{source}`", "", text, ""])

    return "\n".join(lines).rstrip() + "\n"


def command_archive(args: argparse.Namespace) -> int:
    root = repo_root()
    state = read_state(root)
    if state["status"] != "APPROVED":
        raise UserError(f"archive requires APPROVED, got {state['status']}")
    if not PASS_ID_RE.fullmatch(args.pass_id):
        raise UserError("pass id must be numeric")
    ensure_clean_tracked(root)
    if state.get("gold"):
        ensure_head(root, state["review_head"])

    out_path = (
        ensure_repo_contained(root, resolve_path(root, args.out), "archive output")
        if args.out
        else ensure_repo_contained(
            root,
            project_review_archive_path(root, state, args.pass_id),
            "archive output",
        )
    )
    if out_path.exists() and not args.force:
        raise UserError(f"archive already exists: {rel(root, out_path)}")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    archive_path = rel(root, out_path)
    out_path.write_text(render_archive(state, args.pass_id, archive_path))
    print(f"archived review artifacts to {rel(root, out_path)}")
    friction = update_process_friction(root, state, args.pass_id, archive_path)
    if friction:
        print(f"recorded learning candidates in {friction}")
    return 0


def project_commit_root(root: Path, project: str) -> Path:
    if not PROJECT_RE.fullmatch(project):
        raise UserError("invalid project slug")
    directory = root / "projects" / project
    if directory.resolve() != directory or not (directory / "project.conf").is_file():
        raise UserError("project must have a project.conf in a non-symlinked project directory")
    return directory


def validate_project_file(root: Path, project: str, name: str) -> Path:
    path = Path(name)
    if (path.is_absolute() or path.as_posix() != name or len(path.parts) < 3
            or path.parts[:2] != ("projects", project)
            or any(part in {".", "..", ".git"} for part in path.parts)
            or any(char in name for char in "*?[]\\\n\r\0")):
        raise UserError(f"expected an explicit file path under projects/{project}/: {name!r}")
    target = root / path
    if target.resolve() != target or target.is_symlink():
        raise UserError(f"project file must not use symlinks: {name}")
    if target.exists() and not target.is_file():
        raise UserError(f"expected a file, not a directory or special file: {name}")
    return target


def review_range(root: Path, project: str) -> tuple[str, str]:
    project_commit_root(root, project)
    state = read_state(root)
    if state["status"] not in REVIEW_READY_STATUSES or state.get("project") != project:
        raise UserError("expected a ready review for the selected project")
    base, head = state.get("review_base"), state.get("review_head")
    for sha in (base, head):
        if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", sha):
            raise UserError("expected full commit IDs for the review range")
    ensure_head(root, head)
    return base, head


def command_review_git(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    base, head = review_range(root, args.project)
    path = f"projects/{args.project}/"
    if args.path is not None:
        validate_project_file(root, args.project, args.path)
        path = args.path
    options = ["--no-color", "--no-ext-diff", "--no-textconv", "--no-renames", "--submodule=short"]
    if args.action != "diff":
        options.extend(["--no-notes", "--no-show-signature", "--oneline"])
    revision = head if args.action == "show" else f"{base}..{head}"
    return subprocess.run([
        "git", "--no-pager", "--no-optional-locks", "--literal-pathspecs",
        args.action, *options, revision, "--", path,
    ], cwd=root).returncode


def review_text(root: Path, project: str, head: str, name: str) -> str:
    """Read one regular blob without checkout filters, textconv or local edits."""
    validate_project_file(root, project, name)
    git = ["--no-replace-objects", "--literal-pathspecs"]
    entry = run_git([*git, "ls-tree", "-lz", head, "--", name], cwd=root)
    metadata, _, path = entry.partition("\t")
    if path != name + "\0" or not metadata.startswith(("100644 blob ", "100755 blob ")):
        raise UserError("expected one regular file committed at the review head")
    _, _, oid, size = metadata.split()
    if int(size) > 16 * 1024 * 1024:
        raise UserError("review text file exceeds 16 MiB")
    try:
        data = subprocess.check_output(["git", *git, "cat-file", "blob", oid], cwd=root)
        text = data.decode("utf-8")
    except subprocess.CalledProcessError as exc:
        raise UserError("cannot read committed project file") from exc
    except UnicodeError as exc:
        raise UserError("expected UTF-8 project text") from exc
    if "\0" in text:
        raise UserError("expected project text without NUL bytes")
    return text


def command_review_search(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    _, head = review_range(root, args.project)
    return search_committed(root, head, args.project, args.path, args)


def search_committed(root: Path, head: str, project: str, path: str, args: argparse.Namespace) -> int:
    if not 1 <= len(args.pattern) <= 512 or any(c in args.pattern for c in "\r\n\0"):
        raise UserError("expected a single-line expression of 1–512 characters")
    if args.start < 1:
        raise UserError("start line must be positive")
    source = io.StringIO(review_text(root, project, head, path))
    for _ in range(args.start - 1):
        if not source.readline():
            break
    # Feed only the selected blob to ripgrep. Never load user presets or treat
    # any part of the pattern as an option, filename or shell command.
    try:
        result = subprocess.run(
            ["rg", "--no-config", "--no-heading", "--no-filename", "--line-number",
             "--color=never", "--max-count=201", "-e", args.pattern, "--", "-"],
            input=source.read().encode("utf-8"), cwd=root, capture_output=True, timeout=5,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise UserError(f"review search failed: {exc}") from exc
    if result.returncode not in (0, 1):
        raise UserError(f"review search failed: {result.stderr.decode('utf-8', 'replace').strip()}")
    matches = []
    next_line = None
    remaining = 32768
    for row in result.stdout.decode("utf-8").split("\n"):
        if not row:
            continue
        number, _, line = row.partition(":")
        match = {"line": int(number) + args.start - 1, "text": line.removesuffix("\r")}
        remaining -= len(json.dumps(match))
        if len(matches) == 200 or remaining < 0:
            if not matches:
                raise UserError(f"matching line {match['line']} exceeds the review output limit")
            next_line = match["line"]
            break
        matches.append(match)
    print(json.dumps({"review_head": head, "path": path, "matches": matches, "next_line": next_line}))
    return 0


def configured_file(config: str, project: str, keys: tuple[str, ...], folder: str, extension: str) -> str:
    """Accept one literal filename without sourcing project.conf."""
    values = []
    assignment = re.compile(r"^\s*(?:export\s+)?(?:" + "|".join(keys) + r")\b")
    for line in config.split("\n"):
        if assignment.match(line):
            try:
                tokens = shlex.split(line, comments=True)
            except ValueError as exc:
                raise UserError(f"invalid {folder} assignment") from exc
            if tokens[:1] == ["export"]:
                tokens = tokens[1:]
            if len(tokens) != 1 or not tokens[0].startswith(tuple(key + "=" for key in keys)):
                raise UserError(f"expected a literal {folder} assignment")
            values.append(tokens[0].split("=", 1)[1])
    prefix = f"projects/{project}/{folder}/"
    filename = rf"[A-Za-z0-9][A-Za-z0-9_. ()-]*\.(?i:{extension})"
    if len(values) != 1 or not re.fullmatch(re.escape(prefix) + filename, values[0]):
        raise UserError(f"expected one literal .{extension} file directly under {prefix} in project.conf")
    return values[0]


def reference_name(config: str, project: str) -> str:
    return configured_file(config, project, ("REF_NES", "REF_BIN"), "reference", "nes")


@contextmanager
def open_reference(root: Path, name: str):
    # Open each component relative to its parent so a swapped link cannot
    # redirect this untracked input. Nonblocking opens also let us reject FIFOs.
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        with ExitStack() as stack:
            path = Path(name)
            parent = os.open(root, flags | os.O_DIRECTORY)
            stack.callback(os.close, parent)
            for part in path.parent.parts:
                parent = os.open(part, flags | os.O_DIRECTORY, dir_fd=parent)
                stack.callback(os.close, parent)
            fd = os.open(path.name, flags, dir_fd=parent)
            stack.callback(os.close, fd)
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                raise UserError("expected a regular reference ROM with one link")
            if info.st_size < 16 or os.pread(fd, 4, 0) != b"NES\x1a":
                raise UserError("reference is missing its iNES header")
            yield fd, info.st_size
    except OSError as exc:
        raise UserError(f"cannot read reference ROM: {exc}") from exc


def read_reference_window(root: Path, name: str, offset: int, length: int) -> bytes:
    with open_reference(root, name) as (fd, size):
        if offset + length > size:
            raise UserError("range extends past the reference ROM")
        data = os.pread(fd, length, offset)
        if len(data) != length:
            raise UserError("short read from reference ROM")
        return data


def rom_number(value: str) -> int:
    if re.fullmatch(r"0[xX][0-9a-fA-F]+", value):
        return int(value, 16)
    if re.fullmatch(r"[0-9]+", value):
        return int(value, 10)
    raise argparse.ArgumentTypeError("expected decimal or 0x hexadecimal bytes")


def command_review_rom(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    _, head = review_range(root, args.project)
    if not 1 <= args.length <= 512:
        raise UserError("expected a length of 1–512 bytes")
    config = review_text(root, args.project, head, f"projects/{args.project}/project.conf")
    name = reference_name(config, args.project)
    data = read_reference_window(root, name, args.offset, args.length)
    rows = [{"offset": args.offset + i, "hex": data[i:i + 16].hex(" ")} for i in range(0, len(data), 16)]
    print(json.dumps({"review_head": head, "path": name, "rows": rows}, indent=2))
    return 0


def review_analogue(root: Path, project: str, head: str) -> str:
    from scorecard_analogue import analogue_from_text

    path = f"projects/{project}/docs/reverse_engineering/PROGRESS_SCORECARD.md"
    try:
        analogue = analogue_from_text(review_text(root, project, head, path), path, unique=True)
    except ValueError as exc:
        raise UserError(str(exc)) from exc
    if not analogue or analogue in {"none", project.lower()} or not PROJECT_RE.fullmatch(analogue):
        raise UserError("expected a distinct pass-1 analogue at the review head")
    return analogue


def review_ines_layout(header: bytes, file_size: int, name: str) -> tuple[int, int, int]:
    """Match read_ines using only the header and the length of the guarded file."""
    # Structured review tickets pin nes_graphics.py by hash. Keep the bounded
    # reader here and check it against read_ines in the compatibility tests.
    from nes_graphics import CHR_UNIT, HEADER_SIZE, INES_MAGIC, PRG_UNIT, TRAINER_SIZE

    if len(header) < HEADER_SIZE or header[:4] != INES_MAGIC:
        raise UserError(f"not an iNES file: {name}")
    prg_units, chr_units = header[4], header[5]
    if header[7] & 0x0C == 0x08:
        if header[9] & 0x0F == 0x0F or header[9] >> 4 == 0x0F:
            raise UserError("NES 2.0 exponent-multiplier sizes are not supported")
        prg_units |= (header[9] & 0x0F) << 8
        chr_units |= (header[9] >> 4) << 8
    start = HEADER_SIZE + (TRAINER_SIZE if header[6] & 0x04 else 0)
    prg_size, chr_size = prg_units * PRG_UNIT, chr_units * CHR_UNIT
    if file_size < start + prg_size + chr_size:
        raise UserError(f"truncated iNES file: {name}")
    return start, prg_size, chr_size


def reference_program(root: Path, project: str, head: str) -> tuple[dict, bytes]:
    from nes_graphics import HEADER_SIZE

    config = review_text(root, project, head, f"projects/{project}/project.conf")
    name = reference_name(config, project)
    with open_reference(root, name) as (fd, size):
        start, length, _ = review_ines_layout(os.pread(fd, HEADER_SIZE, 0), size, name)
        if not 0 < length <= 4 * 1024 * 1024:
            raise UserError("comparison requires a nonempty PRG of at most 4 MiB")
        data = os.pread(fd, length, start)
        if len(data) != length:
            raise UserError("short read from reference PRG")
    return {"project": project, "prg_start": start, "prg_bytes": length,
            "prg_sha256": hashlib.sha256(data).hexdigest()}, data


def command_review_analogue(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    _, head = review_range(root, args.project)
    analogue = review_analogue(root, args.project, head)
    if args.action == "search":
        config = review_text(root, analogue, head, f"projects/{analogue}/project.conf")
        path = configured_file(config, analogue, ("ASM_FILE",), "asm", "asm")
        return search_committed(root, head, analogue, path, args)

    if len(args.spans) % 2 or not 2 <= len(args.spans) <= 64:
        raise UserError("expected 1–32 offset/length pairs")
    pairs = list(zip(args.spans[::2], args.spans[1::2]))
    if any(not 1 <= n <= 512 for _, n in pairs) or sum(n for _, n in pairs) > 4096:
        raise UserError("expected 1–512 bytes per span and at most 4096 bytes total")
    source, program = reference_program(root, args.project, head)
    target, other = reference_program(root, analogue, head)
    rows = []
    for offset, length in pairs:
        pos = offset - source["prg_start"]
        if pos < 0 or pos + length > len(program):
            raise UserError("each span must be wholly inside the active PRG")
        span = program[pos:pos + length]
        matches = []
        hit = other.find(span)
        while hit != -1 and len(matches) < 16:
            matches.append(target["prg_start"] + hit)
            hit = other.find(span, hit + 1)
        rows.append({"offset": offset, "length": length, "match_offsets": matches, "truncated": hit != -1})
    print(json.dumps({"review_head": head, "source": source, "analogue": target, "spans": rows}))
    return 0


def project_symbol_matches(root: Path, project: str, name: str, symbols: list[str]) -> dict:
    project_commit_root(root, project)
    target = validate_project_file(root, project, name)
    if not symbols or len(symbols) > 64 or any(
        not re.fullmatch(r"[A-Za-z_@][A-Za-z0-9_@.]*", symbol) for symbol in symbols
    ):
        raise UserError("supply 1–64 literal assembly symbols, not options or expressions")
    pattern = re.compile(r"(?<![A-Za-z0-9_@.])(?:" + "|".join(map(re.escape, symbols)) + r")(?![A-Za-z0-9_@.])")
    try:
        lines = target.read_text().splitlines()
    except (OSError, UnicodeError) as exc:
        raise UserError(f"cannot read project text file: {exc}") from exc
    return {"path": name, "symbols": symbols, "matches": [
        {"line": number, "text": line}
        for number, line in enumerate(lines, 1) if pattern.search(line)
    ]}


def command_find_project_symbols(args: argparse.Namespace) -> int:
    result = project_symbol_matches(repo_root().resolve(), args.project, args.path, args.symbols)
    print(json.dumps(result, indent=2))
    return 0


def project_tool_argv(root: Path, project: str, driver: str, arguments: list[str], prefix: str) -> list[str]:
    project_commit_root(root, project)
    if not re.fullmatch(prefix + r"_[A-Za-z0-9_]+\.py", driver):
        raise UserError(f"project tool filename must match {prefix}_<scenario>.py")
    path = validate_project_file(root, project, f"projects/{project}/tools/trace/{driver}")
    if not path.is_file():
        raise UserError(f"project tool does not exist: {path}")
    if any("\0" in argument for argument in arguments):
        raise UserError("project tool arguments cannot contain NUL bytes")
    return [sys.executable, str(path), *arguments]


def project_trace_argv(root: Path, project: str, driver: str, arguments: list[str]) -> list[str]:
    return project_tool_argv(root, project, driver, arguments, "run")


def project_analysis_argv(root: Path, project: str, driver: str, arguments: list[str]) -> list[str]:
    return project_tool_argv(root, project, driver, arguments, "analyze")


def command_trace_project(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    builder = project_analysis_argv if args.command == "analyze-project" else project_trace_argv
    command = builder(root, args.project, args.driver, args.arguments)
    try:
        os.chdir(root)
        os.execv(sys.executable, command)
    except OSError as exc:
        raise UserError(f"cannot start project evidence tool: {exc}") from exc


def command_stage_project(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    project_commit_root(root, args.project)
    tracked = set(run_git(["ls-files", "-z"], cwd=root).split("\0"))
    for name in args.paths:
        target = validate_project_file(root, args.project, name)
        if not target.is_file() and name not in tracked:
            raise UserError(f"file does not exist and is not a tracked deletion: {name}")
    # All paths are checked before Git can change the index; literal mode also
    # prevents repository/environment pathspec settings from broadening a name.
    run_git(["--literal-pathspecs", "add", "--", *args.paths], cwd=root)
    print(f"staged {len(args.paths)} explicit project file(s)")
    return 0


def command_commit_project(args: argparse.Namespace) -> int:
    root = repo_root().resolve()
    directory = project_commit_root(root, args.project)
    names = run_git(["diff", "--cached", "--name-only", "--no-renames", "-z"], cwd=root).split("\0")
    for name in filter(None, names):
        validate_project_file(root, args.project, name)
    message = directory / "tmp" / "commit-message.txt"
    if message.resolve() != message or not message.is_file():
        raise UserError("write the commit message to the project's non-symlinked tmp/commit-message.txt")
    print(run_git(["commit", "--file", str(message), "--"], cwd=root), end="")
    return 0


def command_watch(args: argparse.Namespace) -> int:
    root = repo_root()
    if args.worker_id and not RUN_ID_RE.fullmatch(args.worker_id):
        raise UserError("worker id may contain only letters, digits, dot, underscore, and dash")
    deadline = time.time() + args.timeout if args.timeout is not None else None
    seen_path: Path | None = None
    while True:
        try:
            state = read_state(root)
            if "structured_review" in state or getattr(args, "expected_run_id", None) is not None:
                module = structured_module()
                if module is None:
                    raise UserError("STRUCTURED_TOOLING_UNAVAILABLE")
                try:
                    state = module.watch_state(sys.modules[__name__], root,
                                               getattr(args, "expected_run_id", None))
                except ValueError as exc:
                    raise UserError(str(exc)) from None
        except UserError as exc:
            if str(exc) in ("REVIEW_STATE_BUSY", "VALIDATION_IN_PROGRESS", "REVIEW_RESTORE_IN_PROGRESS"):
                print(f"waiting for {args.role} turn: {exc}", file=sys.stderr, flush=True)
                if args.once:
                    return 3
                if deadline is not None and time.time() >= deadline:
                    print(f"timed out waiting for {args.role} turn", file=sys.stderr)
                    return 4
                time.sleep(args.interval if deadline is None else
                           max(0, min(args.interval, deadline - time.time())))
                continue
            if str(exc) != "agent review state is not initialized; run init first" or args.once:
                raise
            if deadline is not None and time.time() >= deadline:
                print(f"timed out waiting for {args.role} turn", file=sys.stderr)
                return 4
            time.sleep(args.interval)
            continue
        actor = next_actor_for(state) if not args.project or state.get("project") == args.project else None
        if actor == args.role:
            prompt = state.get("prompts", {}).get(args.role)
            if not prompt:
                raise UserError(f"state says {args.role} owns the turn but no prompt is recorded")
            marker = f"{args.worker_id}-{args.role}" if args.worker_id else args.role
            seen_path = run_dir(root, state) / "workers" / f"{marker}.seen"
            token = notify_token(state, args.role)
            previous = seen_path.read_text().strip() if seen_path.exists() else ""
            if previous != token:
                context = getattr(args, "prompt_context", None)
                if context:
                    context_file = require_file(root, context, "prompt context")
                    context_text = resolve_path(root, context_file).read_text()
                    if not context_text.strip():
                        raise UserError("prompt context is empty")
                    delivery = seen_path.with_suffix(".prompt.md")
                    atomic_write(delivery, resolve_path(root, prompt).read_text()
                                 + "\n\n" + context_text)
                    prompt = rel(root, delivery)
                run_notify(root, args, state, args.role, prompt)
                seen_path.parent.mkdir(parents=True, exist_ok=True)
                seen_path.write_text(token + "\n")
                if args.once:
                    return 0
                time.sleep(args.interval)
                continue
            if args.once:
                print(f"no new {args.role} turn")
                return 3
        elif args.once:
            print(f"not {args.role} turn; current actor is {actor or 'none'}")
            return 3

        if deadline is not None and time.time() >= deadline:
            print(f"timed out waiting for {args.role} turn", file=sys.stderr)
            return 4
        time.sleep(args.interval)


class SingleUseAction(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        # Permission prefixes name this option's value; later flags must not override it.
        if getattr(namespace, self.dest, None) is not None:
            raise argparse.ArgumentError(self, f"{self.option_strings[0]} must be supplied exactly once")
        setattr(namespace, self.dest, values)


def structured_module():
    # Older isolated handoff installations copy this script and its ordinary
    # dependencies. They may keep ordinary reviews, but cannot open structured
    # state without the complete service package.
    try:
        from structured_pass import structured_handoff
        return structured_handoff
    except ModuleNotFoundError as exc:
        if exc.name != "structured_pass":
            raise
        return None


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, help="anchor the handoff to this checkout")
    parser.add_argument("--expected-run-id", help="structured bridge run binding")
    sub = parser.add_subparsers(dest="command", required=True)
    structured_handoff = structured_module()
    if structured_handoff is not None:
        structured_handoff.register(sub)

    init = sub.add_parser("init", help="create a review run")
    init.add_argument("--project", required=True)
    init.add_argument("--base", required=True)
    init.add_argument("--head", required=True)
    init.add_argument("--run-id", required=True)
    init.add_argument("--max-rounds", type=int, default=3)
    init.add_argument("--reviewer", default="reviewer")
    init.add_argument("--implementer", default="implementer")
    init.add_argument("--allow-process-range", action="store_true")
    init.add_argument("--allow-unresolved-lxxxx", action="store_true")
    init.set_defaults(func=command_init)

    start = sub.add_parser("start-pass", help="initialize and ready a committed pass")
    start.add_argument("--project", action=SingleUseAction, required=True)
    start.add_argument("--pass-id", required=True)
    start.add_argument(
        "--base",
        help="review base (default: HEAD~2 for pass 0; HEAD~1 otherwise)",
    )
    start.add_argument("--head", default="HEAD")
    start.add_argument("--run-id")
    start.add_argument("--max-rounds", type=int, default=3)
    start.add_argument("--reviewer", default="reviewer")
    start.add_argument("--implementer", default="implementer")
    start.add_argument("--allow-process-range", action="store_true")
    start.add_argument("--allow-unresolved-lxxxx", action="store_true")
    start.add_argument("--gold", action="store_true", help="final whole-project assessment; approval requires strict project-ci")
    start.add_argument(
        "--learning",
        default="_None._",
        help="Learning Candidates text for the generated implementation note",
    )
    start.set_defaults(func=command_start_pass)

    ready = sub.add_parser("ready", help="mark committed pass ready for review")
    ready.add_argument("--note", required=True)
    ready.add_argument("--head", help="validate a committed repair of an unfinished initial handoff")
    ready.add_argument("--packet")
    ready.add_argument("--generate-packet", action="store_true")
    ready.set_defaults(func=command_ready)

    request = sub.add_parser("request-changes", help="record requested changes")
    request.add_argument("--window", help="structured review ticket artifact")
    request.add_argument("--review", required=True)
    request.set_defaults(func=command_request_changes)

    approve = sub.add_parser("approve", help="record approval")
    approve.add_argument("--window", help="structured review ticket artifact")
    approve.add_argument("--review", required=True)
    approve.set_defaults(func=command_approve)

    archive = sub.add_parser("archive", help="archive durable review artifacts")
    archive.add_argument("--pass-id", required=True)
    archive.add_argument("--out")
    archive.add_argument("--force", action="store_true")
    archive.set_defaults(func=command_archive)

    reready = sub.add_parser("reready", help="mark fixes ready for rereview")
    reready.add_argument("--response", required=True)
    reready.add_argument("--head", required=True)
    reready.add_argument("--packet")
    reready.add_argument("--generate-packet", action="store_true")
    reready.set_defaults(func=command_reready)

    status = sub.add_parser("status", help="print current state")
    status.add_argument("--json", action="store_true")
    status.set_defaults(func=command_status)

    checkout = sub.add_parser("checkout-status", help="inspect live branch, HEAD and worktree without writes")
    checkout.set_defaults(func=command_checkout_status)

    inspect = sub.add_parser("review-git", help="read committed project changes for a ready review", allow_abbrev=False)
    inspect.add_argument("project")
    inspect.add_argument("action", choices=("diff", "log", "show"))
    inspect.add_argument("path", nargs="?")
    inspect.set_defaults(func=command_review_git)

    search = sub.add_parser("review-search", help="search one committed project file with ripgrep", allow_abbrev=False)
    search.add_argument("project")
    search.add_argument("path")
    search.add_argument("pattern")
    search.add_argument("start", type=int, nargs="?", default=1, help="first line to search, one-based")
    search.set_defaults(func=command_review_search)

    rom = sub.add_parser("review-rom", help="inspect 1–512 bytes from the configured reference", allow_abbrev=False)
    rom.add_argument("project")
    rom.add_argument("offset", type=rom_number, help="file byte offset including the header")
    rom.add_argument("length", type=rom_number)
    rom.set_defaults(func=command_review_rom)

    analogue = sub.add_parser("review-analogue", help="inspect the committed pass-1 analogue", allow_abbrev=False)
    analogue.add_argument("project")
    analogue.set_defaults(func=command_review_analogue)
    actions = analogue.add_subparsers(dest="action", required=True)
    search = actions.add_parser("search", help="search the analogue's committed assembly", allow_abbrev=False)
    search.add_argument("pattern")
    search.add_argument("start", type=int, nargs="?", default=1, help="first line to search, one-based")
    compare = actions.add_parser("compare", help="find active PRG spans in the analogue PRG", allow_abbrev=False)
    compare.add_argument("spans", nargs="+", type=rom_number, metavar="NUMBER",
                         help="pairs of file offset (including header) and byte count")

    search = sub.add_parser("find-project-symbols", help="read whole-symbol uses in one project text file", allow_abbrev=False)
    search.add_argument("project")
    search.add_argument("path")
    search.add_argument("symbols", nargs="+")
    search.set_defaults(func=command_find_project_symbols)

    trace = sub.add_parser("trace-project", help="run a trusted project tools/trace/run_*.py driver", allow_abbrev=False)
    trace.add_argument("project")
    trace.add_argument("driver")
    trace.add_argument("arguments", nargs=argparse.REMAINDER)
    trace.set_defaults(func=command_trace_project)

    analysis = sub.add_parser("analyze-project", help="run a trusted project tools/trace/analyze_*.py analyzer", allow_abbrev=False)
    analysis.add_argument("project")
    analysis.add_argument("driver")
    analysis.add_argument("arguments", nargs=argparse.REMAINDER)
    analysis.set_defaults(func=command_trace_project)

    artifact = sub.add_parser("import-artifact", help="copy a project tmp review, response or coordinator observation into the current run")
    artifact.add_argument("--kind", choices=("review", "response", "observation"),
                          action=SingleUseAction, required=True)
    artifact.add_argument("--source", required=True)
    artifact.add_argument("--run-id", help="required for observations; must match the current run")
    artifact.set_defaults(func=command_import_artifact)

    stage = sub.add_parser("stage-project", help="stage only explicit files in one project")
    stage.add_argument("project")
    stage.add_argument("paths", nargs="+")
    stage.set_defaults(func=command_stage_project)

    commit = sub.add_parser("commit-project", help="commit only the selected project's staged changes")
    commit.add_argument("project")
    commit.set_defaults(func=command_commit_project)

    watch = sub.add_parser("watch", help="notify when a role owns the next turn")
    watch.add_argument("--role", choices=["implementer", "reviewer"], required=True)
    watch.add_argument("--project", help="notify only for this project")
    watch.add_argument("--worker-id", help="notification identity for a new pair of agent sessions")
    watch.add_argument("--notify")
    watch.add_argument("--prompt-context", help="append this context file to a delivery copy; keep the saved prompt unchanged")
    watch.add_argument("--once", action="store_true")
    watch.add_argument("--timeout", type=float, default=None)
    watch.add_argument("--interval", type=float, default=2.0)
    watch.set_defaults(func=command_watch)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.repo is not None:
            root = Path(run_git(["rev-parse", "--show-toplevel"], cwd=args.repo).strip()).resolve()
            if root != args.repo.resolve():
                raise UserError("--repo must name the checkout root")
            os.chdir(root)
        structured_handoff = structured_module()
        if structured_handoff is None:
            root = repo_root()
            try:
                header = json.loads(state_path(root).read_text())
            except (OSError, ValueError):
                header = {}
            if (getattr(args, "window", None) or args.expected_run_id or
                    isinstance(header, dict) and "structured_review" in header):
                raise UserError("STRUCTURED_TOOLING_UNAVAILABLE")
        else:
            try:
                outcome = structured_handoff.dispatch(sys.modules[__name__], args)
            except ValueError as exc:
                raise UserError(str(exc)) from None
            if outcome is not None:
                return outcome
        return args.func(args)
    except UserError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
