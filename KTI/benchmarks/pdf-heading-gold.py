#!/usr/bin/env python3
"""Score candidate PDF headings against hand-labelled public rendered pages."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kti import digest, pdf_locations


def run(repository):
    gold = json.loads(Path(__file__).with_suffix(".json").read_text())
    result = {"pages": 0, "true_positive": 0, "false_positive": 0, "false_negative": 0}
    errors = []
    for doc in gold["documents"]:
        path = doc["path"]
        data = subprocess.check_output(["git", "-C", str(repository), "show",
                                        f"{gold['revision']}:{path}"])
        if digest(data) != doc["sha256"]:
            raise ValueError(f"wrong PDF bytes for {path}")
        xml = subprocess.run(["pdftotext", "-bbox-layout", "-", "-"], input=data,
                             check=True, capture_output=True).stdout
        candidates, page_count, _, _ = pdf_locations(xml, path, doc["sha256"])
        for page, labels in doc["pages"].items():
            page_num = int(page)
            if not 1 <= page_num <= page_count:
                raise ValueError(f"gold page out of range: {page}")
            expected = Counter(map(tuple, labels))
            predicted = Counter((kind, loc["printed_label"]) for kind, loc, _, _ in candidates
                                if loc["pdf_page"] == page_num)
            result["pages"] += 1
            result["true_positive"] += sum((expected & predicted).values())
            result["false_positive"] += sum((predicted - expected).values())
            result["false_negative"] += sum((expected - predicted).values())
            if expected != predicted:
                errors.append({"path": path, "page": page_num,
                               "extra": sorted((predicted - expected).elements()),
                               "missing": sorted((expected - predicted).elements())})
    return result | {"errors": errors}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.repository), ensure_ascii=False, indent=2))
