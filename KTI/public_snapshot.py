#!/usr/bin/env python3
"""Build candidate locators from pinned Papers Git trees, not a dirty checkout."""
import argparse
import json
import posixpath
import re
import subprocess
import tempfile
from pathlib import Path

from kti import TEX, connect, tex_index

SOURCES = {
    "paper-02-v5": "02-v5-mcfg-regular-skeletons/main.tex",
    "paper-09": "09_typed-fcp-fkp/main.tex",
    "paper-11": "11_sigma-grammar-quantitative-learning/main.tex",
    "paper-12": "12_two-hole-distributional-learning/main.tex",
    "paper-13-bplus": "13_arity-and-positive-evidence/main.tex",
    "paper-13-stage9": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec19-audited": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec20": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec27": "13_arity-and-positive-evidence/main.tex",
    "paper-13-cp325": "13_arity-and-positive-evidence/main.tex",
    "paper-13-cp328": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec29": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec26": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec23": "13_arity-and-positive-evidence/main.tex",
    "paper-13-formal-exposition": "13_arity-and-positive-evidence/main.tex",
    "paper-13-dec17-revision": "13_arity-and-positive-evidence/main.tex",
}


def collect(repo, revision, keys):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("give a full Git commit SHA")
    with tempfile.TemporaryDirectory() as tmp, connect(":memory:") as db:
        root = Path(tmp)
        for key in keys:
            entry = SOURCES[key]
            # Archived papers retain their original locators at older pinned revisions.
            if key in {"paper-11", "paper-12"}:
                exists = subprocess.run(["git", "-C", str(repo), "cat-file", "-e",
                                         f"{revision}:{entry}"], capture_output=True)
                if exists.returncode != 0:
                    entry = "archive/" + entry
            directory = str(Path(entry).parent)
            members = set(git("ls-tree", "-r", "--name-only", "-z", revision, "--",
                              directory).decode().split("\0"))
            pending, seen = [entry], set()
            # Prepare only reachable TeX inputs, avoiding unrelated archive blobs.
            # Use the same entrypoint-first resolution as tex_index.
            while pending:
                name = pending.pop()
                if name in seen or name not in members:
                    continue
                seen.add(name)
                data = git("show", f"{revision}:{name}")
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                tex = re.sub(r"(?m)(?<!\\)%.+$", "", data.decode())
                for token in TEX.finditer(tex):
                    include = token.group(5)
                    if not include:
                        continue
                    inc = Path(include)
                    if not inc.suffix:
                        inc = inc.with_suffix(".tex")
                    primary = posixpath.normpath(str(Path(entry).parent / inc))
                    fallback = posixpath.normpath(str(Path(name).parent / inc))
                    pending.append(primary if primary in members else fallback)
            stats = tex_index(db, root, entry, key, revision)
            if not stats["records"] or stats["skipped"]:
                raise ValueError(f"{key}: empty index or unresolved TeX: {stats['skipped']}")
        return [json.loads(row[0]) for row in db.execute(
            "SELECT payload FROM locator ORDER BY source_key, id")]


def annotate(rows, notes):
    identity = lambda row: (row["source"], row["edition"], row["locator"].get("label"))
    allowed = {"assumptions", "conclusion", "concepts", "formulas", "status",
               "math_status", "content_provenance"}
    index = {identity(row): row for row in rows if row["locator"].get("label")}
    seen = set()
    for note in notes:
        target = (note["source"], note["edition"], note["label"])
        if target in seen or target not in index:
            raise ValueError(f"duplicate or stale annotation: {target}")
        patch = {key: val for key, val in note.items() if key not in ("source", "edition", "label")}
        if not patch.keys() <= allowed:
            raise ValueError(f"unsupported annotation fields: {patch.keys() - allowed}")
        index[target].update(patch)
        seen.add(target)
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    p.add_argument("revision")
    p.add_argument("source", nargs="+", choices=sorted(SOURCES))
    p.add_argument("--annotations", type=Path)
    a = p.parse_args()
    rows = collect(a.repository, a.revision, sorted(set(a.source)))
    if a.annotations:
        rows = annotate(rows, json.loads(a.annotations.read_text()))
    for row in rows:
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
