#!/usr/bin/env python3
"""Score the unchanged PDF extractor on visually labelled, held-out pages."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kti import PDF_EXTRACTOR, digest, pdf_locations


def run(directory):
    documents = json.loads(Path(__file__).with_suffix(".json").read_text())
    summary = {}
    details = []
    for doc in documents:
        path = directory / doc["file"]
        data = path.read_bytes()
        if digest(data) != doc["sha256"]:
            raise ValueError(f"wrong PDF bytes for {path.name}")
        xml = subprocess.run(["pdftotext", "-bbox-layout", "-", "-"],
                             input=data, check=True, capture_output=True).stdout
        candidates, page_count, empty, _ = pdf_locations(xml, doc["url"], doc["sha256"])
        totals = summary.setdefault(doc["stratum"], Counter())
        for page_key, labels in doc["pages"].items():
            page = int(page_key)
            if not 1 <= page <= page_count:
                raise ValueError(f"gold page out of range: {page}")
            expected = Counter(map(tuple, labels))
            predicted = Counter((kind, loc["printed_label"])
                                for kind, loc, _, _ in candidates if loc["pdf_page"] == page)
            has_text = page not in empty
            totals.update(dict(pages=1, pages_with_text=int(has_text),
                               headings=len(labels), hit=sum((expected & predicted).values()),
                               false_positives=sum((predicted - expected).values())))
            details.append(dict(source=doc["url"], page=page, has_text=has_text,
                                missing=sorted((expected - predicted).elements()),
                                extra=sorted((predicted - expected).elements())))
    return dict(extractor=PDF_EXTRACTOR, by_stratum=summary, pages=details)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the two pinned PDFs")
    args = parser.parse_args()
    print(json.dumps(run(args.directory), ensure_ascii=False, indent=2))
