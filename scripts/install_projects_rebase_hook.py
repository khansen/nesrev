"""Install one local hook without replacing another hook or changing Git config."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


def install() -> Path:
    custom = subprocess.run(["git", "config", "--get", "core.hooksPath"], stdout=subprocess.DEVNULL)
    if custom.returncode != 1:
        raise ValueError("Cannot install with custom or unreadable core.hooksPath")
    common = subprocess.check_output(["git", "rev-parse", "--git-common-dir"], text=True).rstrip("\n")
    directory = Path(common).resolve() / "hooks"
    if directory.is_symlink():
        raise ValueError("Refusing a symlinked Git hooks directory")
    directory.mkdir(exist_ok=True)
    dest = directory / "pre-rebase"
    code = Path(__file__).with_name("git-hooks").joinpath("pre-rebase").read_bytes()
    if dest.is_symlink():
        raise ValueError("Refusing a symlinked pre-rebase hook")
    if dest.is_file() and os.access(dest, os.X_OK) and dest.read_bytes() == code:
        return dest
    # Publish a complete executable in one step. link() fails if any hook exists.
    with tempfile.NamedTemporaryFile(dir=directory) as temp:
        temp.write(code)
        temp.flush()
        os.fchmod(temp.fileno(), 0o700)
        os.link(temp.name, dest)
    return dest


if __name__ == "__main__":
    try:
        print(f"Local projects archive hook installed at {install()}")
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        sys.exit(f"Hook installation refused: {error}")
