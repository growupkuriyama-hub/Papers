#!/usr/bin/env python3
"""Index the pinned bilingual December 23 revision in entrypoint order."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from public_snapshot import SOURCES, collect, annotate

SOURCE = "paper-13-dec23"
EDITION = "bac43d4bcff83080f6ed468ba6afc8960aaa961c"
MAIN = SOURCES[SOURCE]
JP_MAIN = str(Path(MAIN).parent / "japanese/main_JP.tex")
BEGIN = re.compile(r"^\s*\\begin\{(theorem|lemma|corollary|proposition|definition\*?|example)\}(?:\[([^\]]*)\])?(?:\\label\{([^}]+)\})?")
INPUT = re.compile(r"^\\input\{([^{}]+)\}", re.M)


def roster(main, read):
    """This edition has flat inputs and one section-shared theorem counter."""
    section = counter = 0
    rows = []
    for name in INPUT.findall(read(main)):
        path = str(Path(main).parent / (name + ".tex"))
        for line, body in enumerate(read(path).splitlines(), 1):
            if body.startswith(r"\section{"):
                section += 1
                counter = 0
            m = BEGIN.match(body)
            if not m:
                continue
            kind, heading, label = m.groups()
            if not section:
                raise ValueError("environment before section")
            number = None
            if kind != "definition*":
                counter += 1
                number = f"{section}.{counter}"
            rows.append(dict(kind=kind.rstrip("*"), number=number,
                             label=label, heading=heading, path=path, line=line))
    return rows


def number(rows, english, japanese, *, source=SOURCE, edition=EDITION,
           expected_count=48, expected_numbered=47):
    identity = lambda r: (r["kind"], r["number"], r["label"])
    if [identity(r) for r in english] != [identity(r) for r in japanese]:
        raise ValueError("English/Japanese roster mismatch")
    if len(english) != expected_count or sum(r["number"] is not None for r in english) != expected_numbered:
        raise ValueError("unexpected pinned roster")
    locations = {(r["locator"]["path"], r["locator"]["line"]): r for r in rows}
    if len(locations) != len(english) or len(rows) != len(locations):
        raise ValueError("unexpected extracted locations")
    out = []
    for e, j in zip(english, japanese):
        r = locations.pop((e["path"], e["line"]))
        loc = r["locator"]
        if ((r["source"], r["edition"], r["kind"], loc.get("label")) !=
                (source, edition, e["kind"], e["label"]) or "lean" in r):
            raise ValueError("stale locator")
        if e["number"] is not None:
            loc["printed_label"] = e["number"]
            r["numbering_provenance"] = dict(edition=edition, path=e["path"], line=e["line"])
        r["parallel_locator"] = dict(path=j["path"], line=j["line"], heading=j["heading"])
        if j["heading"]:
            r["concepts"] = [j["heading"]]
        out.append(r)
    if locations:
        raise ValueError("unreconciled locators")
    return out


def snapshot(repo, notes):
    def read(path):
        return subprocess.check_output(["git", "-C", str(repo), "show",
                                        f"{EDITION}:{path}"], text=True)
    rows = number(collect(repo, EDITION, [SOURCE]), roster(MAIN, read), roster(JP_MAIN, read))
    rows = annotate(rows, notes)
    for r in rows:
        if r.get("status") == "source_checked_locator":
            p = r["content_provenance"]
            if (p["english_line"], p["japanese_line"]) != (
                    r["locator"]["line"], r["parallel_locator"]["line"]):
                raise ValueError("annotation source anchor mismatch")
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    notes = json.loads((Path(__file__).parent / "records/annotations-13-dec23.json").read_text())
    for row in snapshot(p.parse_args().repository, notes):
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))
