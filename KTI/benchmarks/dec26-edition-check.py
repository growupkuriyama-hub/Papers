#!/usr/bin/env python3
"""Edition isolation and targeted phrase retrieval, not a proof audit."""
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from contextlib import closing

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from kti import connect, curated_index, locate, search, search_japanese
from paper13_dec26 import SOURCE, EDITION

CASES = [
    ("power-en", "What bounds the number of copies of an idempotent-typed word repeated inside a single slot of a shortest completion?", "lem:powerbound"),
    ("power-ja", "最短充足語の一つの空所に、型が冪等な語が何度も並ぶとき、反復回数は何で抑えられる？", "lem:powerbound"),
    ("transient-en", "Which idempotent fibres consist of pairwise commuting words outside the minimal ideal?", "def:transient"),
    ("transient-ja", "最小イデアルの外の冪等元について可換条件とは？", "def:transient"),
    ("completion-en", "When is every feasible pattern guaranteed a polynomial length completion uniformly in rank?", "th:completion"),
    ("completion-ja", "ランクに制限を置かず実現可能パターンの充足語が多項式長になる条件", "th:completion"),
]

def run():
    old = HERE.parent / "records/papers-13-dec23.jsonl"
    current = HERE.parent / "records/papers-13-dec26.jsonl"
    rows = list(map(json.loads, current.read_text().splitlines()))
    base = []
    for row in rows:
        r = {k:v for k,v in row.items() if k not in
             ("assumptions", "conclusion", "concepts", "content_provenance")}
        r["status"] = "candidate"
        heading = row["parallel_locator"]["heading"]
        if heading:
            r["concepts"] = [heading]
        base.append(r)
    report = {"edition": EDITION, "record_sha256": hashlib.sha256(current.read_bytes()).hexdigest(),
              "controls": {}, "ranks": []}
    with TemporaryDirectory() as folder, closing(connect(":memory:")) as db, closing(connect(":memory:")) as raw:
        p = Path(folder) / "base.jsonl"
        p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in base))
        list(curated_index(raw, old))
        list(curated_index(raw, p))
        for file in (old,current):
            list(curated_index(db,file))
        def labels(source,key):
            return [r["locator"].get("label") for r in locate(db, source, key)]
        report["controls"] = {"old_2.6": labels("paper-13-dec23", "2.6"),
                              "new_2.6": labels(SOURCE, "2.6"),
                              "old_boolean": labels("paper-13-dec23", "th:boolean"),
                              "new_boolean": labels(SOURCE, "th:boolean")}
        for name,q,target in CASES:
            def rank(index):
                results = (search_japanese(index,q,SOURCE,limit=5) if name.endswith("-ja")
                           else search(index,q,match="any",source=SOURCE,limit=5))
                return next((i for i,r in enumerate(results,1) if
                             (r["source"],r["edition"],r["locator"].get("label")) ==
                             (SOURCE,EDITION,target)),None)
            report["ranks"].append(dict(id=name,label=target,baseline=rank(raw),annotated=rank(db)))
    return report

if __name__ == "__main__":
    print(json.dumps(run(),ensure_ascii=False,indent=2))
