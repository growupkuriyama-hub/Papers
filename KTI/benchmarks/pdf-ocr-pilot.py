#!/usr/bin/env python3
"""Evaluate strict OCR heading recovery on the pinned scan fixture only."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kti import KIND_PATTERN, digest

# Measure exact spellings without guessing OCR edits or counting prose mentions.
HEADING = re.compile(r"^\s*(" + KIND_PATTERN + r")\s+"
                     r"((?:[IVXLCDM]+\.)?\d+(?:\.\d+)*)\.(?:\s|$)", re.I)


def run(path):
    fixture = Path(__file__).with_name("pdf-heldout.json")
    scan, = (d for d in json.loads(fixture.read_text()) if d["stratum"] == "scan")
    data = path.read_bytes()
    if digest(data) != scan["sha256"]:
        raise ValueError("wrong original scan bytes")
    results = []
    for page, labels in scan["pages"].items():
        img = subprocess.run(["pdftoppm", "-f", page, "-l", page, "-r", "300",
                              "-png", "-singlefile", "-"],
                             input=data, check=True, capture_output=True).stdout
        expected = Counter(map(tuple, labels))
        for mode in (3, 6, 11):
            ocr = subprocess.run(["tesseract", "stdin", "stdout", "-l", "eng",
                                  "--psm", str(mode)], input=img, check=True,
                                 capture_output=True).stdout.decode()
            candidates = Counter((m[1].lower(), m[2].upper())
                                 for line in ocr.splitlines() if (m := HEADING.match(line)))
            results.append(dict(page=int(page), mode=mode, expected=len(labels),
                                hit=sum((expected & candidates).values()),
                                extras=sum((candidates - expected).values()),
                                missing=sorted((expected - candidates).elements())))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.scan), indent=2))
