#!/usr/bin/env python3
"""Small cross-edition lexical baseline; no translations or ranking changes."""
from contextlib import closing
import json
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from kti import connect, curated_index, locate, search

TARGET = "paper-13-dec20"
OLD = "paper-13-dec19-audited"
EXPOSITION = "paper-13-formal-exposition"


def key(row):
    return [row["source"], row["locator"].get("label")]


def first_rank(rows, accepts):
    return next((i for i, row in enumerate(rows, 1) if accepts(row)), None)


def run():
    cases = json.loads((HERE / "edition-queries.json").read_text())
    out = {"exact_number_controls": [], "lexical_scoped": [], "lexical_unscoped": []}
    with closing(connect(":memory:")) as db:
        manifest = json.loads((HERE / "edition-retrieval-corpus.json").read_text())
        for name, checksum in manifest.items():
            path = HERE.parent / "records" / name
            if hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
                raise ValueError(f"frozen #903 corpus changed: {name}")
            list(curated_index(db, path))
        for case in cases:
            label, number = case["label"], case["number"]
            exact, = locate(db, TARGET, number)
            assert key(exact) == [TARGET, label], case
            if "old_number" in case:
                old, = locate(db, OLD, case["old_number"])
                distractor, = locate(db, TARGET, case["old_number"])
                assert key(old) == [OLD, label], case
                assert key(distractor) == [TARGET, case["distractor"]], case
                out["exact_number_controls"].append(case["id"])
            if label == "lem:geometry" and case["id"] == "geometry-ja":
                old, = locate(db, EXPOSITION, number)
                assert old["edition"] != exact["edition"], case
                assert (old["locator"]["line"], exact["locator"]["line"]) == (528, 499), case
                out["exact_number_controls"].append(case["id"])
            for lane, scope in (("lexical_scoped", TARGET), ("lexical_unscoped", None)):
                rows = [key(row) for row in search(db, case["query"], match="any",
                                                  source=scope, limit=5)]
                out[lane].append({
                    "id": case["id"],
                    "label_rank": first_rank(rows, lambda r: r[1] == label),
                    "edition_and_label_rank": first_rank(rows, lambda r: r == [TARGET, label]),
                    "top": rows[0] if rows else None,
                })
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
