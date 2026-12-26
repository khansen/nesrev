#!/usr/bin/env python3
"""Print and validate the pass-1 prior-project analogue from a scorecard."""

from __future__ import annotations

import re
import sys
from pathlib import Path


ANALOGUE_RE = re.compile(
    r"\bAnalogue:\s*([a-z0-9_-]+)\s*\([^)]+\S\)",
    flags=re.IGNORECASE,
)


def error(message: str) -> None:
    print(f"scorecard_analogue: {message}", file=sys.stderr)


def analogue_from_text(text: str, path: str, *, optional: bool = False, unique: bool = False) -> str | None:
    """Use the same pass-1 row for the reuse check and committed review inputs."""
    header: list[str] | None = None
    pass_one_rows: list[tuple[int, list[str]]] = []
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not (line.startswith("|") and line.endswith("|")):
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if cells and cells[0] == "pass_id":
            if unique and (cells.count("notes") != 1 or (header is not None and cells != header)):
                raise ValueError(f"expected consistent scorecard headers with one notes column in {path}")
            header = cells
        elif cells and cells[0] == "1":
            if unique and header is None:
                raise ValueError(f"missing header before pass 1 in {path}")
            pass_one_rows.append((lineno, cells))

    if not pass_one_rows:
        return None
    if header is None or "notes" not in header:
        raise ValueError(f"invalid scorecard header in {path}: missing notes column")
    if len(pass_one_rows) != 1:
        row_lines = ", ".join(str(lineno) for lineno, _ in pass_one_rows)
        raise ValueError(f"invalid pass-1 scorecard rows in {path}: found at lines {row_lines}")

    lineno, cells = pass_one_rows[0]
    if len(cells) != len(header):
        raise ValueError(f"invalid pass-1 scorecard row at {path}:{lineno}: column count mismatch")

    notes = cells[header.index("notes")]
    if unique and len(re.findall(r"\bAnalogue:", notes, re.IGNORECASE)) != 1:
        raise ValueError(f"{path}:{lineno}: expected exactly one Analogue declaration")
    analogue = ANALOGUE_RE.search(notes)
    if analogue is None:
        if optional:
            return None
        raise ValueError(
            f"{path}:{lineno}: pass 1 notes must record "
            "'Analogue: <project_slug|none> "
            "(<applied pattern or reason it did not fit>)'"
        )
    return analogue.group(1).lower()


def main(argv: list[str]) -> int:
    optional = "--optional" in argv
    paths = [arg for arg in argv if arg != "--optional"]
    if len(paths) != 1 or len(paths) != len(argv) - int(optional):
        error("usage: scorecard_analogue.py <PROGRESS_SCORECARD.md> [--optional]")
        return 64

    path = Path(paths[0])
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        error(f"failed to read {path}: {exc}")
        return 65
    try:
        analogue = analogue_from_text(text, str(path), optional=optional)
    except ValueError as exc:
        error(str(exc))
        return 1
    if analogue:
        print(analogue)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
