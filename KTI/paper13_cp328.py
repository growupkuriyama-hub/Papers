#!/usr/bin/env python3
"""Index CP328's frozen bilingual manuscript, not a subsequent revision."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from paper13_dec23 import number, roster
from public_snapshot import SOURCES, collect

SOURCE = "paper-13-cp328"
EDITION = "6478503df2ff7044eccd56785632e63f6b06ba73"
AUDIT = "acf7990bd1a9bf617f8dc1a06fcbc229cc248d93"
PROOF = "5fb7656b0a61b46779ee38942128d5efe94313bb"
RUN = 52152273146
MAIN = SOURCES[SOURCE]
ROOT = str(Path(MAIN).parent)
JP_MAIN = ROOT + "/japanese/main_JP.tex"
COVERAGE = ROOT + "/formalization/COVERAGE_DEC28.md"
REPORT = ROOT + "/formalization/checkpoints/328-dec28-printed-forms.md"
MATH = {"theorem", "lemma", "proposition", "corollary"}

def bind(rows, coverage, report, source_blobs, audit_blobs):
    if len(source_blobs) != 20 or source_blobs != audit_blobs:
        raise ValueError("bilingual TeX differs from CP328 source")
    if EDITION[:8] not in coverage or any(str(x) not in report for x in (EDITION[:8], PROOF, RUN)):
        raise ValueError("incorrect CP328 audit pins")
    table = {}
    for line, text in enumerate(coverage.splitlines(), 1):
        m = re.fullmatch(r"\| (\d+\.\d+) \| `([^`]+)` \| all \| (.+) \|", text)
        if m:
            num, label, scope = m.groups()
            if num in table:
                raise ValueError("duplicate coverage number")
            table[num] = (label, line, scope)
    if len(table) != 41 or len(rows) != 41:
        raise ValueError("unexpected CP328 roster")
    seen = set()
    links = 0
    for r in rows:
        loc = r["locator"]
        num = loc["printed_label"]
        if (r["source"], r["edition"]) != (SOURCE, EDITION) or "lean" in r or num in seen:
            raise ValueError("wrong edition or duplicate locator")
        label, line, scope = table[num]
        # The audit assigns a synthetic name to the unlabelled 5.2 example.
        expected = loc.get("label") or ("completion:example:1" if num == "5.2" and r["kind"] == "example" else None)
        if expected != label:
            raise ValueError("stale coverage label")
        seen.add(num)
        if r["kind"] in MATH:
            links += 1
            limitations = {
                "lem:fewsites": "Formal fringe bound is at most 6b versus printed 2b; same order.",
                "lem:short": "IntervalMinimum premise on the slot/subtree.",
                "lem:powerbound": "SlotMinimum premise.",
                "th:completion": "Constants in Section 5.2 differ slightly: Lean uses m(b+1) blocks and a separate one-letter case.",
                "lem:decomp": "Earlier proof with the same kind of records.",
            }
            if label in limitations:
                scope += " " + limitations[label]
            r["lean"] = dict(status="mapped_via_audited_coverage", coverage=COVERAGE,
                             coverage_line=line, statement_number=num, audit_report=REPORT,
                             verified_baseline=AUDIT, audited_source=EDITION, proof_commit=PROOF,
                             workflow_run=RUN, scope=scope,
                             correspondence="AI crosswalk; not independently reviewed",
                             source_match="identical 20 active English/Japanese TeX blobs")
    if links != 32 or seen != table.keys():
        raise ValueError("incomplete CP328 crosswalk")
    return rows

def snapshot(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True)
    def blobs(rev):
        result = {}
        for directory in (ROOT, ROOT + "/japanese"):
            for line in git("ls-tree", f"{rev}:{directory}").splitlines():
                meta, name = line.split("\t",1)
                if name.endswith(".tex") and meta.split()[1] == "blob":
                    result[f"{directory}/{name}"] = meta.split()[2]
        return result
    def read(path):
        return git("show", f"{EDITION}:{path}")
    rows = number(collect(repo, EDITION, [SOURCE]), roster(MAIN, read), roster(JP_MAIN, read),
                  source=SOURCE, edition=EDITION, expected_count=41, expected_numbered=41)
    return bind(rows, git("show", f"{AUDIT}:{COVERAGE}"), git("show", f"{AUDIT}:{REPORT}"),
                blobs(EDITION), blobs(AUDIT))

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    for row in snapshot(p.parse_args().repository):
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))
