#!/usr/bin/env python3
"""Index the exact Paper 13 manuscript covered by CP320."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from paper13_revision import bind_numbers
from public_snapshot import collect
from stage9_snapshot import KINDS, PAPER

SOURCE = "paper-13-dec19-audited"
EDITION = "c5db9b18098cc6caaa32599c1fb77406df989eb5"
AUDIT = "0341eb8d99095dfd48da2a519bf5ad24548a3c92"
COVERAGE = PAPER + "/formalization/COVERAGE_DEC19.md"
REPORT = PAPER + "/formalization/checkpoints/320-dec19-final-verification.md"


def bind(rows, table):
    numbered = bind_numbers(rows, table, source=SOURCE, edition=EDITION,
                            numbering_path=COVERAGE, numbering_edition=AUDIT)
    targets = [r for r in numbered if r["kind"] in KINDS]
    if len(targets) != 34 or any("label" not in r["locator"] for r in targets):
        raise ValueError("unexpected audited statement roster")
    for r in targets:
        p = r["numbering_provenance"]
        r["lean"] = dict(coverage=COVERAGE, coverage_line=p["line"],
                         statement_number=r["locator"]["printed_label"],
                         audit_report=REPORT, verified_baseline=AUDIT,
                         status="mapped_via_audited_coverage")
    return numbered


def snapshot(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True)
    # Check both active editions, not merely files with numbered English results.
    active = [f"{PAPER}/*.tex", f"{PAPER}/japanese/*.tex"]
    if git("diff", "--name-only", EDITION, AUDIT, "--", *active):
        raise ValueError("active TeX differs between manuscript and audit")
    report = git("show", f"{AUDIT}:{REPORT}")
    if not re.search(r"`" + EDITION + r"`", report):
        raise ValueError("wrong manuscript for audit")
    return bind(collect(repo, EDITION, [SOURCE]), git("show", f"{AUDIT}:{COVERAGE}"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    for row in snapshot(p.parse_args().repository):
        print(json.dumps(row, sort_keys=True, ensure_ascii=False))
