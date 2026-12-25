"""Shared producer/consumer contract for terminal review-packet gate evidence."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shlex
import shutil
from pathlib import Path

from process_friction import structural_lines, unfenced_lines


GATES = {
    "project-verify": "Project Verify Gate",
    "project-process-check": "Project Process Gate",
    "project-docs-check": "Project Docs Gate",
}
SUPPORTING = {
    "cache-preparation": "Cache Preparation",
    "next-pass": "Generated Next-Pass Evidence",
    "proof-debt": "Proof Debt Signals",
    "crosswalk": "Crosswalk Currency",
    "runtime-portability": "Runtime Analyzer Portability",
}
COMMANDS = {**GATES, **SUPPORTING}
TOOLS = {"make", "assembler", "python3", "bash", "git", "rg"}
MAKE_TARGETS = {**{name: name for name in GATES}, "cache-preparation": "project-pass-prep", "next-pass": "project-next-pass"}


class PacketError(ValueError):
    pass


def read_index(packet: bytes) -> str:
    """Locate review evidence in the packet without copying source lines into the handoff."""
    # Read counts LF boundaries. Other separators can occur inside gate output.
    lines = packet.decode("utf-8").replace("\r\n", "\n").split("\n")
    # Packet fences start in column one. Older patches can contain a matching
    # fence after Git's leading context space, even inside the output block.
    outline = ("" if line.startswith((" ```", " ~~~")) else line for line in lines)
    headings = {i: line.rstrip() for i, line in unfenced_lines(outline)
                if line.startswith(("## ", "### "))}
    rows = [
        f"Packet SHA-256 {hashlib.sha256(packet).hexdigest()}",
        "Read the original packet at these one-based line numbers.",
        "In Project Diff, @@ gives the old and new file ranges.",
        "A +; marks added text containing a semicolon, including possible comments.",
        "",
    ]
    in_diff = in_hunk = False
    for i, line in enumerate(lines):
        number = i + 1
        if i in headings:
            in_diff = headings[i] == "### Project Diff"
            in_hunk = False
            rows.append(f"{number} {headings[i]}")
        elif in_diff:
            if line.startswith("diff --git "):
                in_hunk = False
                rows.append(f"{number} {line}")
            elif header := re.match(r"@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@", line):
                in_hunk = True
                rows.append(f"{number} {header[0]}")
            elif in_hunk and line.startswith("+") and ";" in line:
                rows.append(f"{number} +;")
    return "\n".join(rows) + "\n"


def section(document, title, level):
    lines = document.splitlines(keepends=True)
    headings = []
    for index, line in structural_lines(document):
        match = re.fullmatch(r"(#{1,6})\s+(.+?)\s*\n?", line)
        if match:
            headings.append((index, len(match[1]), match[2]))
    matches = [(index, depth) for index, depth, name in headings if depth == level and name == title]
    if len(matches) != 1:
        raise PacketError(f"packet requires exactly one {title} section")
    start, _ = matches[0]
    end = next((index for index, depth, _ in headings if index > start and depth <= level), len(lines))
    return "".join(lines[start + 1:end])


def one_field(body, pattern, field):
    outside = "".join(line for _, line in structural_lines(body))
    matches = re.findall(pattern, outside, re.M)
    if len(matches) != 1:
        raise PacketError(f"packet must declare exactly one {field}")
    return matches[0]


def code_block(body, language):
    matches, content, fence, current_language = [], [], None, None
    for line in body.splitlines(keepends=True):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line.rstrip("\r\n"))
        if fence is None:
            if marker:
                fence, current_language, content = marker[1], marker[2].strip(), []
        elif marker and marker[1][0] == fence[0] and len(marker[1]) >= len(fence) and not marker[2].strip():
            if current_language == language:
                matches.append("".join(content).rstrip("\n"))
            fence = None
        else:
            content.append(line)
    if fence is not None:
        raise PacketError("packet contains an unterminated evidence block")
    if len(matches) != 1:
        raise PacketError(f"packet requires exactly one {language} evidence block")
    return matches[0]


def packet_head(document):
    return one_field(section(document, "Reviewed State", 2),
                     r"^-\s*Review head SHA:\s*`?([0-9a-fA-F]{40})`?\s*$", "Review head SHA").lower()


def evidence_json(value):
    def unique_fields(pairs):
        result = {}
        for key, item in pairs:
            if key in result:
                raise PacketError(f"duplicate JSON evidence field: {key}")
            result[key] = item
        return result
    return json.loads(value, object_pairs_hook=unique_fields)


def command_evidence(document, title):
    body = section(document, title, 3)
    state = one_field(body, r"^State:\s*`review_head ([0-9a-fA-F]{40})`\s*$", f"{title} state").lower()
    raw = one_field(body, r"^Exit status:\s*`([0-9]+|not-run)`\s*$", f"{title} Exit status")
    command = code_block(body, "sh")
    code_block(body, "text")
    return body, {"review_head": state, "command": command,
                  "exit_status": None if raw == "not-run" else int(raw)}


def gate_evidence(document, name):
    body, record = command_evidence(document, COMMANDS[name])
    return body, {"name": name, **record}


def failure_summary(prerequisite, records, state_integrity):
    failures = list(prerequisite["failures"])
    if state_integrity != "pass":
        failures.append("review head or tracked worktree changed during packet generation")
    failures.extend(f"{row['name']} " + ("not run" if row["exit_status"] is None else f"exit {row['exit_status']}")
                    for row in records if row["exit_status"] != 0)
    return failures


def validate_environment(record):
    context = record.get("context")
    if (not isinstance(context, dict) or set(context) != {"doc_root", "crosswalk"}
            or any(not isinstance(value, str) or not value for value in context.values())):
        raise PacketError("prerequisite evidence requires documentation context")
    for group, required in (("tools", TOOLS), ("inputs", {"source", "reference"})):
        entries = record.get(group)
        if not isinstance(entries, dict) or set(entries) != required:
            raise PacketError(f"prerequisite evidence requires complete {group} metadata")
        for name, item in entries.items():
            if not isinstance(item, dict) or item.get("status") not in ("present", "missing", "missing_or_empty", "unreadable"):
                raise PacketError(f"invalid prerequisite metadata: {name}")
            if record["status"] == "pass" and item["status"] != "present":
                raise PacketError(f"prerequisite pass hides unavailable {name}")
            if group == "tools" and (not isinstance(item.get("requested"), str) or not item["requested"]):
                raise PacketError(f"prerequisite evidence requires requested tool: {name}")
            if item["status"] == "present":
                if (not isinstance(item.get("path"), str) or not Path(item["path"]).is_absolute()
                        or not isinstance(item.get("sha256"), str) or not re.fullmatch(r"[0-9a-f]{64}", item["sha256"])):
                    raise PacketError(f"prerequisite evidence requires resolved path and hash: {name}")
                if group == "inputs" and (type(item.get("size")) is not int or item["size"] <= 0):
                    raise PacketError(f"prerequisite evidence requires nonempty input size: {name}")


def validate_command(record, environment, project, base):
    name, command = record["name"], record["command"]
    try:
        argv = shlex.split(command)
    except ValueError as exc:
        raise PacketError(f"invalid evidence command: {exc}") from exc
    assignments = {}
    while argv and re.match(r"^[A-Za-z_][A-Za-z0-9_]*=", argv[0]):
        key, value = argv.pop(0).split("=", 1)
        if key in assignments:
            raise PacketError(f"duplicate command environment assignment: {key}")
        assignments[key] = value
    title = COMMANDS[name]
    if name in MAKE_TARGETS:
        if len(argv) != 3 or argv[1:] != [MAKE_TARGETS[name], f"PROJECT={project}"]:
            raise PacketError(f"{title} does not run its canonical command")
        make, assembler = environment["tools"]["make"], environment["tools"]["assembler"]
        if argv[0] not in (make["requested"], make.get("path")):
            raise PacketError(f"{title} command does not match recorded make tool")
        allowed = {"XASM_BIN"}
        if name == "cache-preparation":
            allowed.update({"PROJECT_PASS_PREP_WRITE_RAW_RAM_REVIEW", "PROJECT_PASS_PREP_CHECK_RAW_RAM_REVIEW"})
            if assignments.get("PROJECT_PASS_PREP_WRITE_RAW_RAM_REVIEW") != "0":
                raise PacketError("Cache Preparation must preserve the authored raw-RAM queue")
            if assignments.get("PROJECT_PASS_PREP_CHECK_RAW_RAM_REVIEW") != "1":
                raise PacketError("Cache Preparation must check closeout reconciliation")
        if name == "next-pass":
            allowed.add("PROJECT_NEXT_PASS_AUTO_PREP")
            if assignments.get("PROJECT_NEXT_PASS_AUTO_PREP") != "0":
                raise PacketError("Next-Pass Evidence must use the packet's prepared cache")
        if name == "project-verify":
            allowed.add("ALLOW_UNRESOLVED_LXXXX")
            if assignments.get("ALLOW_UNRESOLVED_LXXXX", "0") not in {"0", "1"}:
                raise PacketError("invalid verification mode")
        selected = assignments.get("XASM_BIN")
        if selected is None or selected not in (assembler["requested"], assembler.get("path")):
            raise PacketError(f"{title} command does not match recorded assembler")
        if set(assignments) - allowed:
            raise PacketError(f"unexpected {title} command environment")
    elif name == "runtime-portability":
        expected = ["scripts/runtime_evidence_portability.py", "--project", project,
                    "--doc-root", environment["context"]["doc_root"],
                    "--base", base, "--head", record["review_head"]]
        python = environment["tools"]["python3"]
        if (assignments or not argv or argv[0] not in (python["requested"], python.get("path"))
                or argv[1:] != expected):
            raise PacketError(f"{title} does not run its canonical command")
    else:
        python = environment["tools"]["python3"]
        context = environment["context"]
        expected = ["scripts/proof_debt.py"] + (["--crosswalk-only"] if name == "crosswalk" else [])
        expected += [context["doc_root"], context["crosswalk"]]
        if (assignments or not argv or argv[0] not in (python["requested"], python.get("path"))
                or argv[1:] != expected):
            raise PacketError(f"{title} does not run its canonical command")


def validate_portability(record, project, base, head):
    if (not isinstance(record, dict) or type(record.get("schema_version")) is not int
            or record["schema_version"] != 1 or record.get("project") != project
            or record.get("base") != base or record.get("review_head") != head
            or record.get("captures") != "unresolved" or record.get("errors") != []):
        raise PacketError("Runtime Analyzer Portability requires matching successful scope evidence")
    for name in ("trigger_paths", "subjects", "case_ids"):
        items = record.get(name)
        if (not isinstance(items, list) or any(not isinstance(item, str) or not item for item in items)
                or (name != "case_ids" and len(set(items)) != len(items))):
            raise PacketError(f"Runtime Analyzer Portability requires explicit {name}")
    cases = record.get("cases")
    if not isinstance(cases, list):
        raise PacketError("Runtime Analyzer Portability requires case results")
    if record.get("status") == "not-required":
        if (record.get("reason") not in {"no_active_manifest", "no_active_questions", "no_affected_inputs"}
                or cases or record["subjects"] or record["case_ids"]):
            raise PacketError("Runtime Analyzer Portability has inconsistent unaffected scope")
        return
    if (record.get("status") != "pass" or record.get("reason") != "affected_runtime_inputs"
            or not record["trigger_paths"] or not record["subjects"] or not cases):
        raise PacketError("Runtime Analyzer Portability has no executed affected cases")
    identities, pairs = [], []
    for case in cases:
        if not isinstance(case, dict) or not isinstance(case.get("id"), str):
            raise PacketError("Runtime Analyzer Portability has invalid case identity")
        identities.append(case["id"])
        if (any(not isinstance(case.get(key), str) or not case[key] for key in ("subject", "name"))
                or case["id"] != f"{case['subject']}/{case['name']}"):
            raise PacketError("Runtime Analyzer Portability has inconsistent case identity")
        pairs.append((case["subject"], case["name"]))
        expected = case.get("expected_exit")
        if (case.get("status") != "pass" or type(expected) is not int
                or type(case.get("exit_status")) is not int or case["exit_status"] != expected
                or case.get("expect") not in {"accept", "refuse"}
                or (case["expect"] == "accept" and expected != 0)
                or (case["expect"] == "refuse" and not 1 <= expected <= 125)):
            raise PacketError(f"Runtime Analyzer Portability case {case['id']} failed or was not run")
        for name in ("declared_command", "command", "diagnostics"):
            items = case.get(name)
            if not isinstance(items, list) or not items or any(not isinstance(item, str) or not item for item in items):
                raise PacketError(f"Runtime Analyzer Portability case {case['id']} lacks {name}")
        if case.get("matched_diagnostics") != case["diagnostics"]:
            raise PacketError(f"Runtime Analyzer Portability case {case['id']} lacks expected diagnostics")
    if identities != record["case_ids"] or len(set(pairs)) != len(pairs):
        raise PacketError("Runtime Analyzer Portability omitted or duplicated required cases")
    if sorted({subject for subject, _ in pairs}) != sorted(record["subjects"]):
        raise PacketError("Runtime Analyzer Portability case subjects disagree with scope")


def validate_packet(document, expected_head, expected_project=None):
    if packet_head(document) != expected_head.lower():
        raise PacketError("packet review head does not match state")
    try:
        summary = evidence_json(code_block(section(document, "Required Gate Summary", 2), "json"))
    except json.JSONDecodeError as exc:
        raise PacketError(f"invalid terminal gate summary: {exc}") from exc
    if not isinstance(summary, dict) or type(summary.get("schema_version")) is not int or summary["schema_version"] != 3:
        raise PacketError("invalid terminal gate summary schema")
    if summary.get("review_head") != expected_head.lower():
        raise PacketError("terminal gate summary does not match review head")
    project = summary.get("project")
    if not isinstance(project, str) or not re.fullmatch(r"[a-z0-9_-]+", project):
        raise PacketError("terminal gate summary requires project")
    declared = one_field(section(document, "Reviewed State", 2), r"^- Project:\s*`([a-z0-9_-]+)`\s*$", "Project")
    if project != declared or (expected_project is not None and project != expected_project):
        raise PacketError("packet project does not match reviewed state")
    base = one_field(section(document, "Reviewed State", 2),
                     r"^- Base SHA:\s*`([0-9a-f]{40})`\s*$", "Base SHA")
    gates, supporting = summary.get("gates"), summary.get("supporting_evidence")
    if not isinstance(gates, list) or len(gates) != len(GATES):
        raise PacketError("terminal gate summary must include every required gate")
    if not isinstance(supporting, list) or len(supporting) != len(SUPPORTING):
        raise PacketError("terminal summary must include required supporting evidence")
    records = gates + supporting
    seen, failures = set(), []
    for index, record in enumerate(records):
        domain = GATES if index < len(GATES) else SUPPORTING
        if (not isinstance(record, dict) or not isinstance(record.get("name"), str)
                or record["name"] not in domain or record["name"] in seen
                or set(record) != {"name", "review_head", "command", "exit_status"}):
            raise PacketError("unknown or duplicate terminal gate")
        name = record["name"]
        seen.add(name)
        _, actual = gate_evidence(document, name)
        if actual["review_head"] != expected_head.lower():
            raise PacketError(f"{COMMANDS[name]} does not match review head")
        if any(record.get(key) != value for key, value in actual.items()):
            raise PacketError(f"terminal summary disagrees with {COMMANDS[name]}")
        if record.get("exit_status") is not None and type(record["exit_status"]) is not int:
            raise PacketError(f"invalid {COMMANDS[name]} exit status")
        status = actual["exit_status"]
        if status != 0:
            failures.append(f"{COMMANDS[name]} " + ("was not run" if status is None else f"exit status is nonzero: {status}"))
    body, preflight = command_evidence(document, "Build and Fixture Prerequisites")
    try:
        environment_record = evidence_json(code_block(body, "text"))
    except json.JSONDecodeError as exc:
        raise PacketError(f"invalid prerequisite evidence: {exc}") from exc
    if (environment_record != summary.get("environment") or not isinstance(environment_record, dict)
            or not isinstance(environment_record.get("failures"), list)
            or any(not isinstance(item, str) for item in environment_record["failures"])
            or preflight["review_head"] != expected_head.lower()):
        raise PacketError("terminal prerequisite summary disagrees with evidence")
    prerequisite_status = "fail" if environment_record["failures"] else "pass"
    if environment_record.get("status") != prerequisite_status or preflight["exit_status"] != int(prerequisite_status == "fail"):
        raise PacketError("prerequisite status disagrees with observed failures")
    validate_environment(environment_record)
    for record in records:
        validate_command(record, environment_record, project, base)
        if record["name"] == "runtime-portability" and record["exit_status"] == 0:
            body, _ = gate_evidence(document, record["name"])
            try:
                portability = evidence_json(code_block(body, "text"))
            except json.JSONDecodeError as exc:
                raise PacketError(f"invalid Runtime Analyzer Portability evidence: {exc}") from exc
            validate_portability(portability, project, base, expected_head.lower())
    state_integrity = summary.get("state_integrity")
    if not isinstance(state_integrity, str) or state_integrity not in {"pass", "fail"}:
        raise PacketError("terminal summary requires state integrity result")
    if prerequisite_status != "pass":
        failures.extend(environment_record["failures"])
    if state_integrity != "pass":
        failures.append("review head or tracked worktree changed during packet generation")
    if summary.get("failures") != failure_summary(environment_record, records, state_integrity):
        raise PacketError("terminal failure categories disagree with observed results")
    expected_status = "fail" if failures else "pass"
    if summary.get("status") != expected_status:
        raise PacketError("terminal status disagrees with required evidence")
    if failures:
        raise PacketError("packet " + "; ".join(failures))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def environment(source, reference, make, assembler, expected_assembler=None, expected_reference=None,
                doc_root="docs", crosswalk="crosswalk"):
    result = {"tools": {}, "inputs": {}, "failures": [], "context": {"doc_root": doc_root, "crosswalk": crosswalk}}
    for name, executable in (("make", make), ("assembler", assembler), ("python3", "python3"),
                             ("bash", "bash"), ("git", "git"), ("rg", "rg")):
        resolved = shutil.which(executable)
        if resolved is None:
            result["tools"][name] = {"requested": executable, "status": "missing"}
            result["failures"].append(f"missing tool: {name} ({executable})")
        else:
            path = Path(resolved).resolve()
            try:
                result["tools"][name] = {"requested": executable, "path": str(path), "sha256": digest(path), "status": "present"}
            except OSError as exc:
                result["tools"][name] = {"requested": executable, "path": str(path), "status": "unreadable"}
                result["failures"].append(f"unreadable tool {name}: {exc}")
    for name, value in (("source", source), ("reference", reference)):
        path = Path(value).resolve()
        try:
            if not path.is_file() or path.stat().st_size == 0:
                result["inputs"][name] = {"path": str(path), "status": "missing_or_empty"}
                result["failures"].append(f"missing or empty {name} input: {path}")
            else:
                result["inputs"][name] = {"path": str(path), "sha256": digest(path), "size": path.stat().st_size, "status": "present"}
        except OSError as exc:
            result["inputs"][name] = {"path": str(path), "status": "unreadable"}
            result["failures"].append(f"unreadable {name} input: {exc}")
    for name, expected, actual in (
        ("assembler", expected_assembler, result["tools"]["assembler"].get("sha256")),
        ("reference", expected_reference, result["inputs"]["reference"].get("sha256")),
    ):
        if expected and (not re.fullmatch(r"[0-9a-fA-F]{64}", expected) or expected.lower() != actual):
            result["failures"].append(f"{name} SHA-256 mismatch against supplied expectation")
    result["status"] = "fail" if result["failures"] else "pass"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    preflight = commands.add_parser("environment")
    for name in ("source", "reference", "make", "assembler", "output", "doc-root", "crosswalk"):
        preflight.add_argument("--" + name, required=True)
    preflight.add_argument("--expected-assembler")
    preflight.add_argument("--expected-reference")
    summary = commands.add_parser("summary")
    for name in ("head", "project", "environment", "state-integrity"):
        summary.add_argument("--" + name, required=True)
    for name in COMMANDS:
        summary.add_argument("--" + name + "-command", required=True)
        summary.add_argument("--" + name + "-exit", required=True)
    args = parser.parse_args()
    if args.action == "environment":
        result = environment(args.source, args.reference, args.make, args.assembler,
                             args.expected_assembler, args.expected_reference, args.doc_root, args.crosswalk)
        payload = json.dumps(result, indent=2) + "\n"
        Path(args.output).write_text(payload)
        print(payload, end="")
        return int(result["status"] != "pass")
    prerequisite = json.loads(Path(args.environment).read_text())
    exits = lambda raw: None if raw == "not-run" else int(raw)
    records = [{"name": name, "review_head": args.head,
                "command": getattr(args, name.replace("-", "_") + "_command"),
                "exit_status": exits(getattr(args, name.replace("-", "_") + "_exit"))} for name in COMMANDS]
    failures = failure_summary(prerequisite, records, args.state_integrity)
    print(json.dumps({"schema_version": 3, "review_head": args.head, "project": args.project,
                      "environment": prerequisite, "state_integrity": args.state_integrity,
                      "gates": records[:len(GATES)], "supporting_evidence": records[len(GATES):],
                      "failures": failures, "status": "fail" if failures else "pass"}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
