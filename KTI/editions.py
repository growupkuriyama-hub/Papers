#!/usr/bin/env python3
"""Compare pinned TeX claim spans without claiming mathematical equivalence."""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kti import digest
from links import read_records, spans, stripped


def fingerprints(row, reader):
    loc = row["locator"]
    if loc["path"] != loc["end_path"]:
        return {}
    raw = reader(row["edition"], loc["path"])
    _, segments = spans(stripped(raw), loc, row["kind"])
    # Hash actual slices, not the masked input used to find source ranges.
    return {kind: digest(raw[a:b].encode()) for kind, a, b in segments}


def compare(records, old_source, new_source, reader):
    if old_source == new_source:
        raise ValueError("select different source tracks")
    def track(source):
        rows = [r for r in records if r["source"] == source]
        if not rows:
            raise ValueError(f"unknown source track: {source}")
        by_label = {r["locator"]["label"]: r for r in rows if "label" in r["locator"]}
        return by_label, len(rows) - len(by_label), rows[0]["edition"]
    def anchor(row):
        return {k: row[k] for k in ("id", "kind", "locator")}
    def match(a, b):
        return ("not_compared" if a is None or b is None else
                "identical_bytes" if a == b else "different_bytes")
    left, lu, le = track(old_source)
    right, ru, re = track(new_source)
    rows = []
    for label in sorted(left.keys() | right.keys()):
        a, b = left.get(label), right.get(label)
        item = {"label": label, "old": anchor(a) if a else None, "new": anchor(b) if b else None}
        if a and b:
            x, y = fingerprints(a, reader), fingerprints(b, reader)
            item.update(statement=match(x.get("statement"), y.get("statement")),
                        adjacent_proof_body=match(x.get("adjacent_proof"), y.get("adjacent_proof")))
        else:
            item["statement"] = "old_index_only" if a else "new_index_only"
        rows.append(item)
    return {
        "old": {"source": old_source, "edition": le, "unlabelled_not_compared": lu},
        "new": {"source": new_source, "edition": re, "unlabelled_not_compared": ru},
        "summary": dict(Counter(r["statement"] for r in rows)),
        "entries": rows,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    p.add_argument("old_source")
    p.add_argument("new_source")
    p.add_argument("record_files", type=Path, nargs="+")
    a = p.parse_args()
    @lru_cache(maxsize=64)
    def read(revision, path):
        return subprocess.check_output(["git", "-C", str(a.repository),
                                        "show", f"{revision}:{path}"]).decode()
    r = compare(read_records(a.record_files), a.old_source, a.new_source, read)
    print(json.dumps(r, sort_keys=True, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
