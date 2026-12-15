#!/usr/bin/env python3
"""Build candidate locators from pinned Papers Git trees, not a dirty checkout."""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

from kti import connect, tex_index

SOURCES = {
    "paper-02-v5": "02-v5-mcfg-regular-skeletons/main.tex",
    "paper-09": "09_typed-fcp-fkp/main.tex",
    "paper-11": "11_sigma-grammar-quantitative-learning/main.tex",
    "paper-12": "12_two-hole-distributional-learning/main.tex",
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
            directory = str(Path(entry).parent)
            for name in git("ls-tree", "-r", "--name-only", "-z", revision, "--",
                            directory).decode().split("\0"):
                # Scan only authors' entrypoints and their TeX dependencies.
                # Archives, Japanese editions, and research notes are not traversed
                # unless part of the entrypoint via input/include.
                if not name.endswith(".tex"):
                    continue
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(git("show", f"{revision}:{name}"))
            stats = tex_index(db, root, entry, key, revision)
            if not stats["records"] or stats["skipped"]:
                raise ValueError(f"{key}: empty index or unresolved TeX: {stats['skipped']}")
        return [json.loads(row[0]) for row in db.execute(
            "SELECT payload FROM locator ORDER BY source_key, id")]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    p.add_argument("revision")
    p.add_argument("source", nargs="+", choices=sorted(SOURCES))
    a = p.parse_args()
    for row in collect(a.repository, a.revision, sorted(set(a.source))):
        print(json.dumps(row, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
