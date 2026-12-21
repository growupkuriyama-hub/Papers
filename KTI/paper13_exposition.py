#!/usr/bin/env python3
"""Index the renumbered Paper 13 edition without inheriting Lean status."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

from public_snapshot import collect, SOURCES

SOURCE = "paper-13-formal-exposition"
EDITION = "f5132d106c6ae2db1b7e25954f4f68dc4db82be8"
DEC20_SOURCE = "paper-13-dec20"
DEC20_EDITION = "f7d1185a25fe385b48985886f8297d67ae730e00"
MAIN = SOURCES[SOURCE]
NOTE = str(Path(MAIN).parent / "research/FORMAL-EXPOSITION-2026-12-20.ja.md")


def number(rows, read, source=SOURCE, edition=EDITION):
    """Reconstruct this edition's shared section counter and verify §2."""
    by_path = defaultdict(dict)
    for row in rows:
        loc = row["locator"]
        if (row["source"], row["edition"]) != (source, edition) or "lean" in row:
            raise ValueError("expected fresh locators for the exposition edition")
        if loc["line"] in by_path[loc["path"]]:
            raise ValueError("multiple environments on one line")
        by_path[loc["path"]][loc["line"]] = row
    section = counter = 0
    done = []
    # The pinned entrypoint has one flat sequence of inputs.
    names = re.findall(r"^\\input\{([^{}]+)\}", read(MAIN), re.M)
    for name in names:
        path = str(Path(MAIN).parent / (name + ".tex"))
        for line, text in enumerate(read(path).splitlines(), 1):
            if text.startswith(r"\section{"):
                section += 1
                counter = 0
            row = by_path[path].pop(line, None)
            if row is None:
                continue
            if not section or not re.match(r"^\s*\\begin\{"+row["kind"]+r"\*?\}", text):
                raise ValueError("unexpected source anchor")
            if r"\begin{definition*}" not in text:
                counter += 1
                row = dict(row, locator=dict(row["locator"], printed_label=f"{section}.{counter}"),
                           numbering_provenance=dict(edition=edition, path=path, line=line))
            done.append(row)
    actual = {r["locator"].get("label"): r["locator"]["printed_label"] for r in done
              if r["locator"].get("printed_label", "").startswith("2.")}
    expected = {label: n for n, label in re.findall(
        r"^\| [^|]+ \| (?:定義|補題|定理|例|命題|系)(2\.\d+) \| `([^\x60]+)`", read(NOTE), re.M)}
    if (any(by_path.values()) or len(done) != 46 or len(expected) != 15 or
            actual != expected or sum("printed_label" in r["locator"] for r in done) != 45):
        raise ValueError("unexpected exposition roster or §2 numbering")
    return done


def snapshot(repo, source=SOURCE):
    edition = {SOURCE: EDITION, DEC20_SOURCE: DEC20_EDITION}[source]
    def read(path):
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{edition}:{path}"], text=True)
    return number(collect(repo, edition, [source]), read, source, edition)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    p.add_argument("--source", choices=(SOURCE, DEC20_SOURCE), default=SOURCE)
    args = p.parse_args()
    for row in snapshot(args.repository, args.source):
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))
