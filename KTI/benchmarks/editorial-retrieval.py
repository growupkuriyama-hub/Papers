#!/usr/bin/env python3
"""Measure fixed Paper 13 queries with and without structured annotations."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kti import connect, curated_index, search

SOURCE = "paper-13-dec17-revision"


def run():
    base = Path(__file__).resolve().parent
    cases = json.loads((base / "editorial-queries.json").read_text())
    record_dir = base.parent / "records"
    annotated = record_dir / "papers-13-dec17-revision.jsonl"
    notes = json.loads((record_dir / "annotations-13-dec17-revision.json").read_text())
    # Remove just the annotation patches, preserving candidate locations and
    # all numbering. No query or ranking rule is changed across the comparison.
    fields = {note["label"]: note.keys() - {"source", "edition", "label"}
              for note in notes}
    rows = list(map(json.loads, annotated.read_text().splitlines()))
    assert {r["locator"]["label"] for r in rows if r["status"] == "source_checked_locator"} == fields.keys()
    for row in rows:
        if row["locator"].get("label") in fields:
            for name in fields[row["locator"]["label"]]:
                del row[name]
            row["status"] = "candidate"
    report = {}
    with TemporaryDirectory() as folder:
        baseline = Path(folder) / "baseline.jsonl"
        baseline.write_text("".join(json.dumps(row) + "\n" for row in rows))
        for name, records in (("locator_only", baseline), ("annotated", annotated)):
            db = connect(":memory:")
            try:
                list(curated_index(db, records))
                ranks = []
                for query, expected in cases:
                    labels = [row["locator"].get("label") for row in
                              search(db, query, source=SOURCE, match="any", limit=5)]
                    ranks.append(labels.index(expected) + 1 if expected in labels else None)
                report[name] = {"ranks_at_5": ranks, "top_1": ranks.count(1),
                                "top_5": sum(r is not None for r in ranks)}
            finally:
                db.close()
    return report


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
