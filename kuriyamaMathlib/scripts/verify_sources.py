#!/usr/bin/env python3
"""Verify hashes and mechanical namespace ports against the pinned Git source."""
import csv
import hashlib
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
records = (root / "SOURCE_MAP.tsv").read_text().splitlines()
prefix = "# commit "
header = records[0].removeprefix(prefix)
commit, source_root = header.split("; source root ")
if not re.fullmatch(r"[0-9a-f]{40}", commit):
    raise SystemExit("invalid source commit")
replacements = {"P11": "KuriyamaMathlib.Foundation", "P13": "KuriyamaMathlib.TypedWords"}
count = 0
for row in csv.DictReader(records[1:], delimiter="\t"):
    original = subprocess.check_output(
        ["git", "show", f"{commit}:{source_root}/{row['source']}"], cwd=root
    )
    if hashlib.sha256(original).hexdigest() != row["source-sha256"]:
        raise SystemExit(f"origin hash mismatch: {row['source']}")
    expected = re.sub(
        rb"\b(P11|P13)\b", lambda m: replacements[m[0].decode()].encode(), original
    )
    if (root / row["port"]).read_bytes() != expected:
        raise SystemExit(f"port discrepancy: {row['port']}")
    count += 1
print(f"{count} source hashes and namespace ports verified")
