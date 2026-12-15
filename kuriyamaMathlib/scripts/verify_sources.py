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

records = (root / "LEGACY_SOURCE_MAP.tsv").read_text().splitlines()
commit, source_root = records[0].removeprefix(prefix).split("; source root ")
if not re.fullmatch(r"[0-9a-f]{40}", commit):
    raise SystemExit("invalid legacy source commit")
count = 0
for row in csv.DictReader(records[1:], delimiter="\t"):
    original = subprocess.check_output(
        ["git", "show", f"{commit}:{source_root}/{row['source']}"], cwd=root
    )
    if hashlib.sha256(original).hexdigest() != row["source-sha256"]:
        raise SystemExit(f"legacy origin hash mismatch: {row['source']}")
    expected = original
    if row["adaptation"] == "remove-legacy-alias":
        expected = expected.replace(
            b"import LeanCfgProject.TCS1.FixedHSubstitutability",
            b"import Mathlib.Data.Set.Basic",
            1,
        )
        start = expected.index(b"abbrev FiniteMonoidObservation")
        end = expected.index(b"/-- The fibre", start)
        expected = expected[:start] + expected[end:]
    elif row["adaptation"] != "verbatim":
        raise SystemExit(f"unknown adaptation: {row['adaptation']}")
    if (root / row["port"]).read_bytes() != expected:
        raise SystemExit(f"legacy port discrepancy: {row['port']}")
    count += 1
print(f"{count} legacy source hashes and ports verified")
