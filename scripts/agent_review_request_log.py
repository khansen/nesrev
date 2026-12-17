"""Record Claude request counts without returning a permission decision."""

import json
import os
import re
import stat
import sys
from datetime import datetime, timezone
from pathlib import Path


def record(role: str) -> None:
    run = os.environ.get("NESREV_REVIEW_RUN", "")
    if role not in ("implementer", "reviewer") or not re.fullmatch(r"tmux-[a-z0-9_]+", run):
        raise ValueError
    event = json.load(sys.stdin)
    name = event.get("hook_event_name")
    if name not in ("SessionStart", "PermissionRequest"):
        raise ValueError
    row = {"utc": datetime.now(timezone.utc).isoformat(), "role": role, "event": name}
    if name == "PermissionRequest":
        tool = event.get("tool_name")
        row["tool"] = tool if tool in ("Bash", "Read", "Edit", "Write", "Glob", "Grep") else "other"

    # The consented copy lives in .agents/permissions, independent of the tool's cwd.
    folder = Path(__file__).parent.parent / "logs" / run
    if folder.resolve(strict=True) != folder or stat.S_IMODE(folder.stat().st_mode) != 0o700:
        raise ValueError
    flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = os.open(folder / "permission-requests.jsonl", flags, 0o600)
    try:
        info = os.fstat(fd)
        if (not stat.S_ISREG(info.st_mode) or info.st_nlink != 1
                or info.st_uid != os.getuid() or stat.S_IMODE(info.st_mode) != 0o600):
            raise ValueError
        line = (json.dumps(row) + "\n").encode()
        if os.write(fd, line) != len(line):
            raise OSError
    finally:
        os.close(fd)


if __name__ == "__main__":
    try:
        record(sys.argv[1])
    except (AttributeError, IndexError, OSError, RecursionError, ValueError):
        # No payloads, tracebacks, decisions or blocking hook exit codes.
        print("NESrev request log incomplete", file=sys.stderr)
        sys.exit(1)
