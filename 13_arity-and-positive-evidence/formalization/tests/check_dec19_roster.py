#!/usr/bin/env python3
"""Check the fixed 19 December Paper 13 statement inventory, not proofs."""

from collections import Counter
from pathlib import Path, PurePosixPath
import re
import subprocess

PAPER = PurePosixPath("13_arity-and-positive-evidence")
OLD = "88ce714dc36650065b0665411e31169c2d2b0f49"
NEW = "374890a45bf62d927f6c9732691754c9242321eb"
RESTATED = "437b9d6f17c7fa6fec6de4f49fc6f136d92e859e"
RECTANGLE = "c5db9b18098cc6caaa32599c1fb77406df989eb5"
ENVIRONMENT = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition\*?|example)\}"
    r"(.*?)\\end\{\1\}",
    re.S,
)
LABEL = re.compile(r"\\label\{([^{}]+)\}")
UNNUMBERED = {"classification:definition*:1", "learning:definition*:1"}
REMOVED = {"cor:cap", "cor:labels", "learning:example:1", "lem:move"}
CHANGED = {
    "ex:cross", "ex:direction", "growth:example:1", "lem:encoded",
    "lem:enlarge", "lem:fewsites", "lem:height", "lem:period", "lem:source",
    "prop:ordinary", "prop:reduced", "prop:sorted", "th:main", "th:pair",
}


def git_text(rev, path):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], encoding="utf-8")


def roster(rev, base, main):
    entries = {}
    for stem in re.findall(r"^\s*\\input\{([^{}]+)\}", git_text(rev, base / main), re.M):
        unnamed = Counter()
        for kind, body in ENVIRONMENT.findall(git_text(rev, base / f"{stem}.tex")):
            label = LABEL.search(body)
            if label:
                key = label[1]
            else:
                unnamed[kind] += 1
                key = f"{stem}:{kind}:{unnamed[kind]}"
            if key in entries:
                raise ValueError(f"duplicate label: {key}")
            entries[key] = (kind, body)
    return entries


def check(old, new):
    if set(new) - set(old) != UNNUMBERED or set(old) - set(new) != REMOVED:
        raise SystemExit("Unexpected additions or removals")
    if {k for k in old.keys() & new.keys() if old[k] != new[k]} != CHANGED:
        raise SystemExit("Unexpected changed statement bodies")
    expected = Counter(lemma=23, theorem=4, proposition=4, corollary=3,
                       definition=3, example=3, **{"definition*": 2})
    if Counter(kind for kind, _ in new.values()) != expected:
        raise SystemExit("Unexpected environment totals")


def main():
    rosters = []
    for base, entry in ((PAPER, "main.tex"), (PAPER / "japanese", "main_JP.tex")):
        old, new = (roster(rev, base, entry) for rev in (OLD, NEW))
        check(old, new)
        restated = roster(RESTATED, base, entry)
        if list(restated) != list(new):
            raise SystemExit("The #852 restatement changed the ordered inventory")
        if {key for key in new if new[key] != restated[key]} != {"lem:onecontext"}:
            raise SystemExit("Unexpected statement changes in #852")
        moved = roster(RECTANGLE, base, entry)
        if list(moved.items()) != list(restated.items()):
            raise SystemExit("The #854 rectangle relocation changed statement bodies")
        rosters.append([(key, kind) for key, (kind, _) in moved.items()])
    if rosters[0] != rosters[1]:
        raise SystemExit("English and Japanese statement inventories differ")
    table = Path(__file__).resolve().parents[1] / "COVERAGE_DEC19.md"
    rows = re.findall(r"^\| [2-8]\.\d+ \| ([^|]+) \|", table.read_text(encoding="utf-8"), re.M)
    row_labels = [label.split("`")[1] if "`" in label else "growth:example:1" for label in rows]
    if row_labels != [key for key, kind in rosters[0] if kind != "definition*"]:
        raise SystemExit("The current numbered crosswalk and active TeX differ")
    print("Both editions and the current crosswalk: 40 numbered entries + 2 unnumbered definitions.")
    print("Against Stage 9: 14 changed entry bodies at #847; 4 removed, 2 added.")
    print("#852 then restated only Lemma 2.1 among these entry bodies.")
    print("#854 changed none of those statement bodies.")
    print("Statement inventory only; no Lean coverage inferred.")


if __name__ == "__main__":
    main()
