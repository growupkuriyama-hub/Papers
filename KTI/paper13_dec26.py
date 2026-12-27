#!/usr/bin/env python3
"""Freeze the December 26 TeX tree separately from earlier audit editions."""
import argparse
import json
import subprocess
from pathlib import Path

from paper13_dec23 import number, roster
from public_snapshot import SOURCES, collect, annotate
from cp323_mapping import checked_bind

SOURCE = "paper-13-dec26"
EDITION = "cfb03d2426cf9f04f55d4b7c23b87f13471c8a27"
MAIN = SOURCES[SOURCE]
JP_MAIN = str(Path(MAIN).parent / "japanese/main_JP.tex")


def snapshot(repo, notes):
    def read(path):
        return subprocess.check_output(["git", "-C", str(repo), "show",
                                        f"{EDITION}:{path}"], text=True)
    rows = number(collect(repo, EDITION, [SOURCE]), roster(MAIN, read),
                  roster(JP_MAIN, read), source=SOURCE, edition=EDITION,
                  expected_count=40, expected_numbered=40)
    rows = annotate(rows, notes)
    for r in rows:
        if r.get("status") == "source_checked_locator":
            p = r["content_provenance"]
            if (p["english_line"], p["japanese_line"]) != (
                    r["locator"]["line"], r["parallel_locator"]["line"]):
                raise ValueError("annotation source anchor mismatch")
    return checked_bind(repo, rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    notes = json.loads((Path(__file__).parent / "records/annotations-13-dec26.json").read_text())
    for row in snapshot(p.parse_args().repository, notes):
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))
