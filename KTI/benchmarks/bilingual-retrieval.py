#!/usr/bin/env python3
"""Development pilot on a frozen edition; annotations and queries not independent."""
from contextlib import closing
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from kti import connect, curated_index, search, search_japanese
from paper13_dec23 import SOURCE, EDITION


def run():
    cases = json.loads((HERE / "edition-queries.json").read_text()) + [
        {"id": "locking-ja", "query": "意味的固定列では、学習者が出す文法自体も固定される？",
         "label": "def:evidence"},
        {"id": "locking-en", "query": "Must the grammar itself stay fixed after a semantic locking sequence?",
         "label": "def:evidence"}]
    path = HERE.parent / "records/papers-13-dec23.jsonl"
    rows = list(map(json.loads, path.read_text().splitlines()))
    baseline = [{k: v for k, v in row.items() if k not in
                 ("concepts", "assumptions", "conclusion", "content_provenance")} for row in rows]
    for row in baseline:
        row["status"] = "candidate"
    report = {"source": SOURCE, "edition": EDITION,
              "record_sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "ranks": []}
    with TemporaryDirectory() as folder, closing(connect(":memory:")) as plain, closing(connect(":memory:")) as annotated:
        base = Path(folder) / "base.jsonl"
        base.write_text("".join(json.dumps(row) + "\n" for row in baseline))
        list(curated_index(plain, base))
        list(curated_index(annotated, path))
        for case in cases:
            def rank(candidates):
                return next((i for i, row in enumerate(candidates, 1)
                             if (row["source"], row["edition"], row["locator"].get("label")) ==
                             (SOURCE, EDITION, case["label"])), None)
            query = case["query"]
            japanese = case["id"].endswith("-ja")
            report["ranks"].append({
                "id": case["id"], "label": case["label"],
                "plain_lexical": rank(search(plain, query, match="any", source=SOURCE, limit=5)),
                "annotated_lexical": rank(search(annotated, query, match="any", source=SOURCE, limit=5)),
                "bilingual_lane": rank(search_japanese(annotated, query, SOURCE, limit=5)
                                       if japanese else search(annotated, query, match="any", source=SOURCE, limit=5))
            })
    return report


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
