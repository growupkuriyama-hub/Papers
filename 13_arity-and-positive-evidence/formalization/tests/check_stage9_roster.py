#!/usr/bin/env python3
"""Check the numbered roster in both active Stage 9 include trees."""
from collections import Counter
from pathlib import Path
import re

PAPER = Path(__file__).resolve().parents[2]
NUMBERED = (
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|example)\}"
    r"(?:\[[^\n]*?\])?(.*?)\\end\{\1\}"
)
LABEL = r"^\s*\\label\{([^{}]+)\}"


def roster(base: Path, main_name: str) -> list[tuple[str, str, str | None]]:
    main = (base / main_name).read_text(encoding="utf-8")
    entries = []
    for include in re.findall(r"\\input\{([^{}]+)\}", main):
        text = (base / f"{include}.tex").read_text(encoding="utf-8")
        for kind, body in re.findall(NUMBERED, text, re.S):
            label = re.search(LABEL, body)
            entries.append((include, kind, label[1] if label else None))
    return entries


def main() -> None:
    english = roster(PAPER, "main.tex")
    japanese = roster(PAPER / "japanese", "main_JP.tex")
    if english != japanese:
        raise SystemExit("English and Japanese numbered rosters differ")
    counts = Counter(kind for _, kind, _ in english)
    expected = Counter(
        lemma=24, theorem=4, proposition=4, corollary=5, definition=3, example=4
    )
    if counts != expected:
        raise SystemExit(f"Unexpected numbered roster: {dict(counts)}")
    table = (PAPER / "formalization" / "COVERAGE_STAGE9.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| [2-8]\.\d+ \| ([^|]+) \|", table, re.M)
    table_labels = [row.split("`")[1] if "`" in row else None for row in rows]
    if table_labels != [label for _, _, label in english]:
        raise SystemExit("Coverage table does not match the ordered TeX labels")
    print(f"Both sources and the coverage table match: {len(english)} entries.")


if __name__ == "__main__":
    main()
