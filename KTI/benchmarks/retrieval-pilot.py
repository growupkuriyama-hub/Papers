#!/usr/bin/env python3
"""Fixed judged queries, not a representative retrieval-quality estimate."""
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kti import connect, curated_index, search, search_formula

TEXT_CASES = [
    ("paper-09", "short stabilization favorable chronological", "thm:qdl-short-orders"),
    ("paper-09", "matched query budget residual fold", "thm:qdl-matched-fold"),
    ("paper-09", "uniform permutation semantic correctness", "prop:qdl-random-fold"),
    ("paper-11", "regular local group representative collapse", "thm:fibre-upper"),
    ("paper-11", "noncommuting multiplication table certificate", "prop:fibre-test"),
    ("paper-11", "automaton pair graph equal length transitions", "prop:fibre-automaton"),
    ("paper-12", "rank cap characteristic samples bounded evidence", "th:main"),
    ("paper-12", "length Parikh normal form common test domain", "th:test"),
    ("paper-12", "independent slots length witness completion", "th:completion"),
]
FORMULA_CASES = [
    ("paper-09", "2ⁿ", {"thm:qdl-short-orders", "thm:qdl-matched-fold"}),
    ("paper-09", "4 (15/16)ᵗ", {"prop:qdl-random-fold"}),
    ("paper-11", "O(|Q|² |Σ|)", {"prop:fibre-automaton"}),
    ("paper-12", r"\(w\sim_s\nf_s(w)\)", {"th:test"}),
    ("paper-09", "2^{n+1}", set()),
    ("paper-09", "2_n", set()),
    ("paper-12", "2ⁿ", set()),
]


def run():
    root = Path(__file__).resolve().parents[1]
    db = connect(":memory:")
    for path in sorted((root / "records").glob("papers-*.jsonl")):
        list(curated_index(db, path))
    report = {}
    for mode in ("all", "any"):
        ranks = []
        for source, query, expected in TEXT_CASES:
            found = [row["locator"].get("label") for row in
                     search(db, query, limit=5, match=mode, source=source)]
            ranks.append(found.index(expected) + 1 if expected in found else None)
        report[mode] = {"ranks_at_5": ranks, "top_1": ranks.count(1),
                        "top_5": sum(rank is not None for rank in ranks)}
    outcomes = [set(r["locator"]["label"] for r in search_formula(db, query, source)) == gold
                for source, query, gold in FORMULA_CASES]
    report["formula"] = {"exact_cases": sum(outcomes), "judged_cases": len(outcomes)}
    return report


if __name__ == "__main__":
    print(json.dumps(run(), ensure_ascii=False, indent=2))
