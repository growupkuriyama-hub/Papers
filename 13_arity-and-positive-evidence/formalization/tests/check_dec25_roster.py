#!/usr/bin/env python3
"""Check the 25 December crosswalk: entries, both languages, Lean names.

This compares inventories only. It proves nothing about the statements.
"""

from pathlib import Path, PurePosixPath
import re
import subprocess

PAPER = PurePosixPath("13_arity-and-positive-evidence")
PIN = "f3d56dd27f80f99c8a397f7433ad35b9f476e6e8"
KINDS = "theorem|lemma|proposition|corollary|definition|example"
ENVIRONMENT = re.compile(r"\\begin\{(" + KINDS + r")\}(.*?)\\end\{\1\}", re.S)
LABEL = re.compile(r"\\label\{([^{}]+)\}")
HERE = Path(__file__).resolve().parents[1]


def git_text(path):
    return subprocess.check_output(["git", "show", f"{PIN}:{path}"], encoding="utf-8", cwd=HERE)


def roster(base, main):
    found, section = [], 0
    for stem in re.findall(r"^\s*\\input\{([^{}]+)\}", git_text(base / main), re.M):
        text = re.sub(r"(?<!\\)%.*", "", git_text(base / f"{stem}.tex"))
        number = unnamed = 0
        for token in re.finditer(r"\\section\{|" + ENVIRONMENT.pattern, text, re.S):
            if token[0].startswith("\\section"):
                section, number = section + 1, 0
                continue
            number += 1
            label = LABEL.search(token[2])
            if not label:
                unnamed += 1
            found.append((number, label[1] if label else f"{stem}:{token[1]}:{unnamed}", token[1]))
    return found


def main():
    english = roster(PAPER, "main.tex")
    japanese = roster(PAPER / "japanese", "main_JP.tex")
    if english != japanese:
        raise SystemExit("English and Japanese inventories differ")
    table = (HERE / "COVERAGE_DEC25.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| \d+\.(\d+) \| `([^`]+)` \| (.*) \|$", table, re.M)
    if [(int(n), label) for n, label, _ in rows] != [(n, label) for n, label, _ in english]:
        raise SystemExit("The crosswalk and the pinned TeX differ")
    declared = set()
    for path in [*HERE.glob("P11/**/*.lean"), *HERE.glob("P13/**/*.lean"), *HERE.glob("*Smoke.lean")]:
        for name in re.findall(
            r"^(?:@\[[^\]]*\] )?(?:noncomputable |protected )*(?:theorem|def|abbrev|structure|inductive) ([\w.'τ₀-₉]+)",
            path.read_text(encoding="utf-8"), re.M):
            declared.add(name.split(".")[-1])
    for _, label, text in rows:
        for name in re.findall(r"`([\w']+)`", text):
            if name not in declared and name != "g":
                raise SystemExit(f"{label}: no Lean declaration named {name}")
    print(f"{len(rows)} entries match in both languages, and every named Lean declaration exists.")


if __name__ == "__main__":
    main()
