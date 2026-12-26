#!/usr/bin/env python3
"""Real subprocess coverage for scoped inspection, trace dispatch, and smoke input."""

import hashlib
import json
import os
import selectors
import shlex
import signal
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import agent_review as review
import agent_review_smoke as smoke
import nes_graphics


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

    def commit(self, subject):
        subprocess.run(["git", "add", "projects"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                        "commit", "--no-gpg-sign", "-qm", subject], cwd=self.root, check=True)
        return review.git_commit("HEAD", self.root)

    def ready_review(self):
        other = self.root / "projects/demo_extra"
        other.mkdir()
        (other / "project.conf").write_text("PROJECT=demo_extra\n")
        base = self.commit("initial")
        self.source.write_text("FirstChange:\n")
        self.commit("first change")
        self.source.write_text("SecondChange:\n")
        (self.project / "notes.md").write_text("Project note\n")
        (other / "notes.md").write_text("Other project\n")
        head = self.commit("second change")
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

    def test_review_search_preserves_expressions_lines_and_review_head(self):
        source = self.project / "table entries.asm"
        source.write_bytes(b"Start:\r\n  LDA $012A\r\n  STA Slot+1\r\n.DB $C0,$C7\r\n.DB $CA\r\n")
        state = self.ready_review()
        source.write_text("Different local copy\n")
        args = ("review-search", "demo", "projects/demo/table entries.asm")
        config = self.root / "ripgrep.conf"
        config.write_text("--invert-match\n")
        with patch.dict(os.environ, RIPGREP_CONFIG_PATH=str(config)):
            result = json.loads(self.run_command(*args, r"\$012[AB]|Slot\+|Missing").stdout)
        self.assertEqual(result["review_head"], state["review_head"])
        self.assertEqual(result["matches"], [{"line": 2, "text": "  LDA $012A"},
                                            {"line": 3, "text": "  STA Slot+1"}])
        data = json.loads(self.run_command(*args, r"^\.DB .*\$C[0-9]\b").stdout)
        self.assertEqual(data["matches"], [{"line": 4, "text": ".DB $C0,$C7"}])
        self.assertIsNone(data["next_line"])
        self.assertEqual(json.loads(self.run_command(*args, "Different").stdout)["matches"], [])

    def test_review_search_inventory_example_reads_the_committed_ledger(self):
        ledger = self.project / "docs/reverse_engineering/inventory/deferrals.csv"
        ledger.parent.mkdir(parents=True)
        ledger.write_text("topic,status\nflags,closed\nmodes,open\n")
        state = self.ready_review()
        ledger.write_text("local,closed\n")
        guide = review.reviewer_inspection_guidance(self.root, "demo")
        examples = [part for part in guide.split("`") if "deferrals.csv" in part]
        self.assertEqual(len(examples), 1)
        args = shlex.split(examples[0])
        self.assertEqual(args[:len(self.command)], self.command)
        result = json.loads(self.run_command(*args[len(self.command):]).stdout)
        self.assertEqual(result["review_head"], state["review_head"])
        self.assertEqual(result["matches"], [{"line": 2, "text": "flags,closed"}])

    def test_review_search_pages_and_rejects_invalid_inputs(self):
        table = self.project / "table.csv"
        table.write_text("row\n" * 201)
        (self.project / "binary.txt").write_bytes(b"row\0secret")
        link = self.project / "link.asm"
        link.symlink_to(table.name)
        self.ready_review()
        link.unlink()  # The committed object is still a link.
        (self.project / "extra.txt").write_text("row")
        args = ("review-search", "demo", "projects/demo/table.csv")
        page = json.loads(self.run_command(*args, "row").stdout)
        self.assertEqual(len(page["matches"]), 200)
        self.assertEqual(page["next_line"], 201)
        last = json.loads(self.run_command(*args, "row", "201").stdout)
        self.assertEqual(last["matches"], [{"line": 201, "text": "row"}])
        self.assertIsNone(last["next_line"])
        self.assertEqual(json.loads(self.run_command(*args, "row", "999999999999999999999").stdout)["matches"], [])
        for path in ("../demo_extra/notes.md", "extra.txt", "link.asm", "binary.txt", "*", ".git/config"):
            with self.subTest(path=path):
                self.assertEqual(self.run_command(*args[:2], "projects/demo/" + path, "row", expected=2).stdout, "")
        for extra in (["("], [""], ["a\nb"], ["a"*513], ["row", "0"], ["--files"], ["row", "--pre", "cmd"]):
            with self.subTest(extra=extra):
                self.assertEqual(self.run_command(*args, *extra, expected=2).stdout, "")

    def test_review_search_size_limit_returns_first_unreported_line(self):
        source = self.project / "long.md"
        source.write_text("x" * 18000 + "\n" + "x" * 18000 + "\n" + "x" * 33000)
        self.ready_review()
        args = ("review-search", "demo", "projects/demo/long.md", "x")
        self.assertEqual(json.loads(self.run_command(*args).stdout)["next_line"], 2)
        self.assertEqual(json.loads(self.run_command(*args, "2").stdout)["next_line"], 3)
        self.assertIn("matching line 3", self.run_command(*args, "3", expected=2).stderr)

    def test_reference_name_accepts_only_one_literal_local_nes(self):
        name = "projects/demo/reference/Test.NES"
        self.assertEqual(review.reference_name(f"export REF_BIN='{name}' # old", "demo"), name)
        for path in ("projects/demo_extra/reference/demo.nes", "/tmp/elsewhere.nes",
                     "projects/demo/reference/../demo.nes", "projects/demo/reference/sub/demo.nes",
                     "projects/demo/tmp/demo.nes", "projects/demo/reference/demo.txt",
                     "projects/demo/reference/$NAME.nes"):
            with self.subTest(path=path), self.assertRaises(review.UserError):
                review.reference_name(f'REF_NES="{path}"', "demo")
        for config in ("", f"REF_NES={name}\nREF_BIN={name}", f"REF_NES={name} ; exit 0"):
            with self.subTest(config=config), self.assertRaises(review.UserError):
                review.reference_name(config, "demo")

    def test_review_rom_never_sources_project_configuration(self):
        (self.project / "project.conf").write_text("REF_NES=$(touch marker)\n")
        self.ready_review()
        result = self.run_command("review-rom", "demo", "0", "4", expected=2)
        self.assertIn("literal reference", result.stderr)
        self.assertFalse((self.root / "marker").exists())

    def test_review_rom_reads_exact_configured_window_in_rereview(self):
        conf = self.project / "project.conf"
        conf.write_text('REF_NES="projects/demo/reference/Some Title.nes"\n')
        state = self.ready_review()
        review.write_state(self.root, dict(state, status="READY_FOR_REREVIEW"))
        rom = self.project / "reference/Some Title.nes"
        rom.parent.mkdir()
        rom.write_bytes(b"NES\x1a" + b"\0"*12 + bytes(range(256))*2)
        conf.write_text("REF_NES=$(touch marker)\n")
        args = ("review-rom", "demo")
        result = json.loads(self.run_command(*args, "0x10", "432").stdout)
        self.assertEqual(result["review_head"], state["review_head"])
        self.assertEqual(result["path"], "projects/demo/reference/Some Title.nes")
        self.assertEqual([r["offset"] for r in result["rows"]], list(range(16, 448, 16)))
        self.assertEqual(b"".join(bytes.fromhex(r["hex"]) for r in result["rows"]), rom.read_bytes()[16:448])
        self.assertFalse((self.root / "marker").exists())
        self.assertEqual(len(json.loads(self.run_command(*args, "16", "0x200").stdout)["rows"]), 32)
        self.assertEqual(json.loads(self.run_command(*args, "0525", "3").stdout)["rows"],
                         [{"offset": 525, "hex": "fd fe ff"}])
        for extra in (["-1", "2"], ["0b11", "2"], ["0", "0"], ["0", "513"], ["527", "2"],
                      ["0", "1", "out"], ["--repo", "other"]):
            with self.subTest(extra=extra):
                self.assertEqual(self.run_command(*args, *extra, expected=2).stdout, "")
        self.assertFalse((self.root / "out").exists())

    def test_review_rom_rejects_aliases_and_non_rom_files(self):
        (self.project / "project.conf").write_text("REF_NES=projects/demo/reference/demo.nes\n")
        self.ready_review()
        rom = self.project / "reference/demo.nes"
        rom.parent.mkdir()
        other = self.root / "other"
        other.mkdir()
        foreign = other / rom.name
        foreign.write_bytes(b"NES\x1a" + bytes(32))
        args = ("review-rom", "demo", "0", "4")
        for variant in ("missing", "wrong-header", "symlink", "hardlink", "fifo", "directory-link"):
            with self.subTest(variant=variant):
                rom.unlink(missing_ok=True)
                if variant == "wrong-header":
                    rom.write_bytes(bytes(32))
                elif variant == "symlink":
                    rom.symlink_to(foreign)
                elif variant == "hardlink":
                    os.link(foreign, rom)
                elif variant == "fifo":
                    os.mkfifo(rom)
                elif variant == "directory-link":
                    rom.parent.rmdir()
                    rom.parent.symlink_to(other)
                self.assertEqual(self.run_command(*args, expected=2).stdout, "")

    def prepare_analogue(self):
        self.card = self.project / "docs/reverse_engineering/PROGRESS_SCORECARD.md"
        self.card.parent.mkdir(parents=True)
        self.card.write_text("| pass_id | notes |\n| 1 | Analogue: prior (compare tables) |\n"
                             "| 2 | Analogue: demo_extra (later) |\n")
        self.prior = self.root / "projects/prior"
        self.asm = self.prior / "asm/Source File.asm"
        self.asm.parent.mkdir(parents=True)
        self.asm.write_text("Table:\n" + "  .DB $02\n" * 201)
        self.config = self.prior / "project.conf"
        self.config.write_text('ASM_FILE="projects/prior/asm/Source File.asm"\n'
                               'REF_BIN=projects/prior/reference/b.nes\n')
        (self.project / "project.conf").write_text("REF_NES=projects/demo/reference/a.nes\n")
        self.active_rom = self.project / "reference/a.nes"
        self.prior_rom = self.prior / "reference/b.nes"

    def write_roms(self):
        for path in (self.active_rom, self.prior_rom):
            path.parent.mkdir()
        # A trainer on one side only. Keep decoys in CHR and the trailing bytes.
        self.active_rom.write_bytes(b"NES\x1a\x01\x00\x04" + bytes(9 + 512)
                                    + b"ABANONE" + bytes(16384 - 7))
        self.prior_rom.write_bytes(b"NES\x1a\x01\x01" + bytes(10) + b"ABABA" + bytes(16384 - 8)
                                   + b"ABA" + b"NONE" + bytes(8192 - 4) + b"NONE")

    def test_analogue_search_uses_only_committed_selector_config_and_source(self):
        self.prepare_analogue()
        self.card.write_text(self.card.read_text() + "\n| pass_id | notes |\n| 3 | later work |\n")
        state = self.ready_review()
        self.card.write_text("Analogue: demo_extra (changed)")
        self.config.write_text("ASM_FILE=$(touch marker)\n")
        self.asm.write_text("uncommitted\n")
        args = ("review-analogue", "demo", "search")
        page = json.loads(self.run_command(*args, r"(?i)missing|\$02").stdout)
        self.assertEqual(page["path"], "projects/prior/asm/Source File.asm")
        self.assertEqual(page["review_head"], state["review_head"])
        self.assertEqual(len(page["matches"]), 200)
        self.assertEqual(page["next_line"], 202)
        last = json.loads(self.run_command(*args, r"\$02", "202").stdout)
        self.assertEqual(last["matches"], [{"line": 202, "text": "  .DB $02"}])
        self.assertIsNone(last["next_line"])
        self.assertEqual(json.loads(self.run_command(*args, "uncommitted").stdout)["matches"], [])
        self.assertFalse((self.root / "marker").exists())
        self.run_command("review-search", "demo", page["path"], "Table", expected=2)
        for extra in (("--files",), ("Table", "--pre", "cmd"), ("projects/demo/notes.md", "Table"),
                      ("x" * 513,), ("Table", "0")):
            self.assertEqual(self.run_command(*args, *extra, expected=2).stdout, "")

    def test_analogue_compare_reports_overlaps_last_byte_and_no_match_in_rereview(self):
        self.prepare_analogue()
        state = self.ready_review()
        review.write_state(self.root, dict(state, status="READY_FOR_REREVIEW"))
        self.write_roms()
        self.config.write_text("REF_NES=projects/demo/reference/a.nes\n")
        args = ("review-analogue", "demo", "compare")
        result = json.loads(self.run_command(*args, "0x210", "3", "531", "4", "16911", "1").stdout)
        self.assertEqual(result["review_head"], state["review_head"])
        for key, project, file, start in (("source", "demo", self.active_rom, 528),
                                          ("analogue", "prior", self.prior_rom, 16)):
            program = file.read_bytes()[start:start + 16384]
            self.assertEqual(result[key], dict(project=project, prg_start=start, prg_bytes=16384,
                                               prg_sha256=hashlib.sha256(program).hexdigest()))
        hit, absent, many = result["spans"]
        self.assertEqual(hit, dict(offset=528, length=3, match_offsets=[16, 18, 16397], truncated=False))
        self.assertEqual(absent, dict(offset=531, length=4, match_offsets=[], truncated=False))
        self.assertEqual(many, dict(offset=16911, length=1, match_offsets=list(range(21, 37)), truncated=True))
        self.prior_rom.write_bytes(b"NES\x1a\x01\x00\x04" + bytes(9) + b"ABA" + bytes(509)
                                   + b"ABA" * 16 + bytes(16384 - 48))
        exact = json.loads(self.run_command(*args, "528", "3").stdout)["spans"][0]
        self.assertEqual(exact["match_offsets"], list(range(528, 576, 3)))
        self.assertFalse(exact["truncated"])

    def test_analogue_compare_rejects_out_of_prg_and_excessive_requests_atomically(self):
        self.prepare_analogue()
        self.ready_review()
        self.write_roms()
        args = ("review-analogue", "demo", "compare")
        for spans in ([], ["528"], ["0", "1"], ["527", "2"], ["528", "3", "16911", "2"],
                      ["528", "0"], ["528", "513"], ["528", "512"] * 9, ["528", "1"] * 33,
                      ["528", "3", "--repo", "other"], ["-1", "2"], ["demo_extra", "2"]):
            with self.subTest(spans=spans[:4]):
                self.assertEqual(self.run_command(*args, *spans, expected=2).stdout, "")
        for count, length in ((8, "512"), (32, "1")):
            data = json.loads(self.run_command(*args, *(["528", length] * count)).stdout)
            self.assertEqual(len(data["spans"]), count)

    def test_analogue_refuses_absent_none_self_and_ambiguous_declarations(self):
        self.prepare_analogue()
        valid = self.card.read_text()
        state = self.ready_review()
        for body, diagnostic in (
                ("", "distinct pass-1"), (valid.replace("prior", "none"), "distinct pass-1"),
                (valid.replace("prior", "demo"), "distinct pass-1"),
                (valid.replace("prior", "prior (one) Analogue: demo_extra"), "exactly one"),
                (valid + "| 1 | Analogue: prior (again) |\n", "pass-1 scorecard rows"),
                (valid + "| pass_id | focus | notes |\n", "consistent scorecard headers"),
                (valid.replace("| pass_id | notes |\n", "") + "| pass_id | notes |\n", "missing header"),
                (valid.replace("prior", "../prior"), "pass 1 notes"),
                (valid.replace("prior", "unavailable"), "regular file")):
            with self.subTest(body=body):
                self.card.write_text(body)
                review.write_state(self.root, dict(state, review_head=self.commit("change declaration")))
                result = self.run_command("review-analogue", "demo", "search", "Table", expected=2)
                self.assertIn(diagnostic, result.stderr)
                self.assertEqual(result.stdout, "")
        self.card.unlink()
        self.card.symlink_to(self.source)
        self.run_command("review-analogue", "demo", "search", "Table", expected=2)

    def test_analogue_rejects_redirected_inputs(self):
        self.prepare_analogue()
        self.config.write_text("ASM_FILE=projects/demo/asm/demo.asm\n"
                               "REF_NES=$(touch marker)\n")
        state = self.ready_review()
        self.write_roms()
        self.assertIn("directly under projects/prior/asm/", self.run_command(
            "review-analogue", "demo", "search", "Table", expected=2).stderr)
        self.assertIn("literal reference", self.run_command(
            "review-analogue", "demo", "compare", "528", "3", expected=2).stderr)
        self.assertFalse((self.root / "marker").exists())
        self.config.write_text('ASM_FILE="projects/prior/asm/Source File.asm"\n'
                               'REF_NES=projects/demo/reference/a.nes\n')
        self.asm.unlink()
        self.asm.symlink_to(self.source)
        review.write_state(self.root, dict(state, review_head=self.commit("redirect both inputs")))
        self.asm.unlink()
        self.asm.write_text("Table:\n")
        self.assertIn("regular file committed", self.run_command(
            "review-analogue", "demo", "search", "Table", expected=2).stderr)
        self.assertIn("directly under projects/prior/reference/", self.run_command(
            "review-analogue", "demo", "compare", "528", "3", expected=2).stderr)

    def test_analogue_header_matches_graphics_reader(self):
        path = self.root / "layout.nes"
        for label, fields, start, prg_units, chr_units in (
                ("legacy trainer", (1, 1, 4, 0, 0, 0xff), 528, 1, 1),
                ("empty PRG", (0, 1, 0, 0, 0, 0), 16, 0, 1),
                ("NES 2.0 PRG high bits", (0, 1, 0, 8, 0, 1), 16, 256, 1),
                ("NES 2.0 CHR high bits", (1, 2, 4, 8, 0, 0x10), 528, 1, 258)):
            with self.subTest(label=label):
                header = b"NES\x1a" + bytes(fields) + bytes(6)
                image = (header + bytes(start - 16) + b"P" * (prg_units * 16384)
                         + b"C" * (chr_units * 8192) + b"tail")
                path.write_bytes(image)
                prg, chr_data = nes_graphics.read_ines(path)
                layout = review.review_ines_layout(header, len(image), path.name)
                self.assertEqual(layout, (start, len(prg), len(chr_data)))
                self.assertEqual(image[start:start + len(prg)], prg)

    def test_analogue_header_matches_graphics_refusals(self):
        path = self.root / "invalid.nes"
        prefix = b"NES\x1a"
        for image, reason in (
                (bytes(16), "not an iNES"),
                (prefix + bytes(11), "not an iNES"),
                (prefix + bytes([0, 0, 0, 8, 0, 0x0f]) + bytes(6), "exponent-multiplier"),
                (prefix + bytes([0, 0, 0, 8, 0, 0xf0]) + bytes(6), "exponent-multiplier"),
                (prefix + bytes([1, 0, 4]) + bytes(9 + 512 + 16384 - 1), "truncated"),
                (prefix + bytes([1, 1]) + bytes(10 + 16384 + 8192 - 1), "truncated")):
            with self.subTest(header=image[:16], length=len(image)):
                path.write_bytes(image)
                with self.assertRaisesRegex(nes_graphics.GraphicsError, reason):
                    nes_graphics.read_ines(path)
                with self.assertRaisesRegex(review.UserError, reason):
                    review.review_ines_layout(image[:16], len(image), path.name)

    def test_analogue_rom_uses_guarded_opens_and_checked_layout(self):
        self.prepare_analogue()
        self.ready_review()
        self.write_roms()
        args = ("review-analogue", "demo", "compare", "528", "3")
        for path in (self.active_rom, self.prior_rom):
            saved = path.with_suffix(".saved")
            path.rename(saved)
            for variant in ("missing", "symlink", "hardlink", "zero", "short", "exponent", "large"):
                with self.subTest(path=path, variant=variant):
                    if variant == "symlink":
                        path.symlink_to(saved)
                    elif variant == "hardlink":
                        os.link(saved, path)
                    elif variant == "zero":
                        path.write_bytes(b"NES\x1a" + bytes(12))
                    elif variant == "short":
                        path.write_bytes(saved.read_bytes()[:-8])
                    elif variant in ("exponent", "large"):
                        with path.open("wb") as f:
                            f.write(b"NES\x1a\x01\x00\x00\x08\x00" + bytes([15 if variant == "exponent" else 1]))
                            f.truncate(16 + 257 * 16384)
                    self.assertEqual(self.run_command(*args, expected=2).stdout, "")
                    path.unlink(missing_ok=True)
            saved.rename(path)

    def test_inspection_requires_current_project_ready_at_head(self):
        (self.project / "project.conf").write_text("REF_NES=projects/demo/reference/demo.nes\n")
        state = self.ready_review()
        (self.project / "reference").mkdir()
        (self.project / "reference/demo.nes").write_bytes(b"NES\x1a" + bytes(32))
        for command in (("review-search", "demo", "projects/demo/notes.md", "note"),
                        ("review-rom", "demo", "0", "4"),
                        ("review-analogue", "demo", "search", "x"),
                        ("review-analogue", "demo", "compare", "16", "4")):
            for change, reason in (({"project": "demo_extra"}, "ready review"),
                                   ({"status": "APPROVED"}, "ready review"),
                                   ({"review_head": state["review_base"]}, "must be checked out")):
                with self.subTest(command=command, change=change):
                    review.write_state(self.root, dict(state, **change))
                    result = self.run_command(*command, expected=2)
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
