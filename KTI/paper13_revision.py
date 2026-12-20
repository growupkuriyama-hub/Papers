#!/usr/bin/env python3
"""Emit Paper 13 editorial locators with printed numbers, not Lean claims."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from public_snapshot import annotate, collect

SOURCE = "paper-13-dec17-revision"
EDITION = "da628025b763f1f5be21fbb7022e1b826cfb57dd"
NUMBER_SOURCE = ("13_arity-and-positive-evidence/formalization/"
                 "COVERAGE_STAGE9.md")
NUMBER_ROW = re.compile(r"^\| (\d+\.\d+) \| (?:`([^`]+)`|([^|]+))")


def bind_numbers(rows, table, *, source=SOURCE, edition=EDITION,
                 numbering_path=NUMBER_SOURCE, numbering_edition=None):
    by_key = {}
    numbers = set()
    for line, text in enumerate(table.splitlines(), 1):
        m = NUMBER_ROW.match(text)
        if not m:
            continue
        number, label, title = m.groups()
        if label:
            key = ("label", label)
        elif title.strip() == "Two occurrences (example)":
            key = ("title", "Two occurrences suffice")
        else:
            raise ValueError("unrecognized unlabelled numbering row")
        if key in by_key or number in numbers:
            raise ValueError("ambiguous numbering")
        by_key[key] = (number, line)
        numbers.add(number)
    result = []
    unnumbered = set()
    for row in rows:
        if row["source"] != source or row["edition"] != edition or "lean" in row:
            raise ValueError("wrong edition or unexpected Lean metadata")
        loc = row["locator"]
        key = (("label", loc["label"]) if "label" in loc
               else ("title", row["heading"].split(" ", 1)[-1]))
        if key in {("title", "Evidence"), ("title", "The tuple operator")}:
            if row["kind"] != "definition" or key in unnumbered:
                raise ValueError("unexpected unnumbered definition")
            unnumbered.add(key)
            result.append(row)
            continue
        try:
            number, line = by_key.pop(key)
        except KeyError as exc:
            raise ValueError(f"no unambiguous printed number for {key}") from exc
        result.append(dict(row, locator=dict(loc, printed_label=number),
                           numbering_provenance=dict(path=numbering_path, line=line,
                                                     edition=numbering_edition or edition)))
    if by_key or len(result) != 42 or len(unnumbered) != 2:
        raise ValueError("unexpected editorial roster")
    return result


def snapshot(repo, with_annotations=True):
    table = subprocess.check_output(["git", "-C", str(repo), "show",
                                     f"{EDITION}:{NUMBER_SOURCE}"], text=True)
    rows = bind_numbers(collect(repo, EDITION, [SOURCE]), table)
    if with_annotations:
        notes = Path(__file__).parent / "records" / "annotations-13-dec17-revision.json"
        rows = annotate(rows, json.loads(notes.read_text()))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument('--without-annotations', action='store_true')
    args = parser.parse_args()
    for entry in snapshot(args.repository, not args.without_annotations):
        print(json.dumps(entry, ensure_ascii=False, sort_keys=True))
