#!/usr/bin/env python3
"""Small targeted diagnostic; questions and annotations are not independent."""
from contextlib import closing
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from kti import connect, curated_index, search, search_japanese, locate
from paper13_dec27 import SOURCE, EDITION

CASES = [
    ("secondhole-en", "What is the price of a second hole for equal blocks and copies?", "prop:secondhole"),
    ("secondhole-ja", "二穴条件で等しい長さの二つのブロックはどうなるか", "prop:secondhole"),
    ("interval-ja", "互いに重ならない区間をすべて同じ語に変更できるとき、その区間数の上界は、置換語と短縮被覆の長さにどう依存する？", "lem:fewsites"),
]

def run():
    path = HERE.parent / "records/papers-13-dec27.jsonl"
    old = HERE.parent / "records/papers-13-dec26.jsonl"
    raw = []
    for row in map(json.loads,path.read_text().splitlines()):
        r = {k:v for k,v in row.items() if k not in ("assumptions","conclusion","concepts","content_provenance")}
        r["status"] = "candidate"
        if row["parallel_locator"]["heading"]:
            r["concepts"] = [row["parallel_locator"]["heading"]]
        raw.append(r)
    out = {"edition":EDITION,"sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"ranks":[]}
    with TemporaryDirectory() as folder, closing(connect(":memory:")) as b, closing(connect(":memory:")) as a:
        f = Path(folder)/"base.jsonl"
        f.write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in raw))
        list(curated_index(b,f)); list(curated_index(a,path))
        for name,q,label in CASES:
            def rank(db):
                rows = (search_japanese(db,q,SOURCE,limit=5) if name.endswith("-ja")
                        else search(db,q,source=SOURCE,match="any",limit=5))
                return next((i for i,r in enumerate(rows,1)
                             if (r["edition"],r["source"],r["locator"].get("label"))==
                             (EDITION,SOURCE,label)),None)
            out["ranks"].append(dict(id=name,target=label,baseline=rank(b),annotated=rank(a)))
        list(curated_index(a,old))
        out["controls"] = {
            "new_secondhole":[r["locator"]["printed_label"] for r in locate(a,SOURCE,"prop:secondhole")],
            "old_secondhole":[r["locator"]["printed_label"] for r in locate(a,"paper-13-dec26","prop:secondhole")],
            "old_3.10":[r["locator"]["label"] for r in locate(a,"paper-13-dec26","3.10")],
            "new_3.10":[r["locator"]["label"] for r in locate(a,SOURCE,"3.10")],
        }
    return out

if __name__=="__main__":
    print(json.dumps(run(),indent=2,ensure_ascii=False))
