"""Maintain edition boundaries even when labels are removed or renumbered."""
import json
from pathlib import Path
import sys
import unittest
from contextlib import closing

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
from paper13_dec26 import SOURCE, EDITION


class Dec26Tests(unittest.TestCase):
    def test_revision_scoped_numbers_and_retired_result(self):
        with closing(kti.connect(":memory:")) as db:
            for track in ("dec23", "dec26"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{track}.jsonl"))
            old, = kti.locate(db, "paper-13-dec23", "2.6")
            self.assertEqual(old["locator"]["label"], "lem:nonadjacent")
            current, = kti.locate(db, SOURCE, "2.6")
            self.assertEqual(current["locator"]["label"], "th:main")
            self.assertEqual((current["locator"]["line"],current["parallel_locator"]["line"]), (433,194))
            self.assertEqual(current["edition"], EDITION)
            self.assertEqual(len(kti.locate(db, "paper-13-dec23", "th:boolean")), 1)
            self.assertFalse(kti.locate(db, SOURCE, "th:boolean"))
            r, = kti.locate(db, SOURCE, "6.7")
            self.assertEqual(r["locator"]["label"], "lem:powerbound")
            self.assertEqual((r["locator"]["line"],r["parallel_locator"]["line"]), (249,118))
            self.assertEqual(kti.search_japanese(db, "最短充足語の一つの空所に、型が冪等な語が何度も並ぶとき、反復回数は何で抑えられる？", SOURCE)[0]["id"],r["id"])

    def test_manifest_and_no_audit_transfer(self):
        rows = [json.loads(line) for line in (ROOT / "records/papers-13-dec26.jsonl").read_text().splitlines()]
        self.assertEqual(len(rows),40)
        self.assertEqual(len({r["locator"]["printed_label"] for r in rows}),40)
        self.assertEqual(sum(r["status"] == "source_checked_locator" for r in rows),4)
        self.assertTrue(all(r["edition"]==EDITION and "lean" not in r
                            and "/japanese/" in r["parallel_locator"]["path"] for r in rows))
