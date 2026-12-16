#!/usr/bin/env python3
"""Index the frozen Stage 9 manuscript and its separately pinned Lean crosswalk."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from public_snapshot import collect

SOURCE = "paper-13-stage9"
EDITION = "88ce714dc36650065b0665411e31169c2d2b0f49"
AUDIT = "dba25f0c21b00ea75bf7ad767aa42f4b2f625e94"
PAPER = "13_arity-and-positive-evidence"
COVERAGE = PAPER + "/formalization/COVERAGE_STAGE9.md"
REPORT = PAPER + "/formalization/checkpoints/311-stage9-final-verification.md"
KINDS = {"lemma", "theorem", "proposition", "corollary"}


def bind(rows, crosswalk):
    entries = {}
    for line, text in enumerate(crosswalk.splitlines(), 1):
        row = re.match(r"^\| (\d+\.\d+) \| `([^`]+)`", text)
        if row:
            number, label = row.groups()
            if label in entries:
                raise ValueError(f"duplicate coverage label: {label}")
            entries[label] = (line, number)
    by_label = {}
    for row in rows:
        label = row["locator"].get("label")
        if row["source"] != SOURCE or row["edition"] != EDITION:
            raise ValueError("only the frozen Stage 9 source can receive this coverage")
        if label:
            if label in by_label:
                raise ValueError(f"duplicate indexed label: {label}")
            by_label[label] = row
    substantive = {label for label, row in by_label.items() if row["kind"] in KINDS}
    if not entries.keys() <= by_label.keys() or not substantive <= entries.keys():
        raise ValueError("the pinned crosswalk and index labels disagree")
    if len(rows) != 44 or len(substantive) != 37:
        raise ValueError("unexpected Stage 9 roster")
    return [
        dict(row, lean={
            "coverage": COVERAGE,
            "coverage_line": entries[row["locator"]["label"]][0],
            "statement_number": entries[row["locator"]["label"]][1],
            "audit_report": REPORT,
            "verified_baseline": AUDIT,
            "status": "mapped_via_audited_coverage",
        }) if row["kind"] in KINDS else row
        for row in rows
    ]


def snapshot(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True)

    # The verification commit may update formalization files but not the
    # inputs indexed from the source commit.
    rows = collect(repo, EDITION, [SOURCE])
    active = sorted({r["locator"][k] for r in rows for k in ("path", "end_path")})
    if git("diff", "--name-only", EDITION, AUDIT, "--", *active):
        raise ValueError("indexed manuscript differs at the verification commit")
    report = git("show", f"{AUDIT}:{REPORT}")
    if EDITION not in report:
        raise ValueError("verification report is not for this manuscript")
    return bind(rows, git("show", f"{AUDIT}:{COVERAGE}"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    args = parser.parse_args()
    for row in snapshot(args.repository):
        print(json.dumps(row, sort_keys=True, ensure_ascii=False))


if __name__ == "__main__":
    main()
