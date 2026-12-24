import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_dec23 as dec23


class Dec23Tests(unittest.TestCase):
    def test_reorganized_roster_and_source_pins(self):
        with kti.connect(":memory:") as db:
            for track in ("dec20", "dec23"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{track}.jsonl"))
            for label, number, en, ja in (
                    ("def:evidence", "2.8", 524, 231), ("th:main", "2.9", 598, 266),
                    ("lem:geometry", "2.5", 384, 160), ("cor:intrinsic", "7.8", 354, 224),
                    ("prop:binary", "3.6", 276, 157), ("cor:letters", "4.5", 100, 66)):
                row, = kti.locate(db, dec23.SOURCE, number)
                self.assertEqual(row["locator"]["label"], label)
                self.assertEqual(row["locator"]["line"], en)
                self.assertEqual(row["parallel_locator"]["line"], ja)
                self.assertEqual(row["edition"], dec23.EDITION)
                self.assertNotIn("lean", row)
            old, = kti.locate(db, "paper-13-dec20", "2.15")
            self.assertEqual(old["locator"]["label"], "cor:intrinsic")
            self.assertFalse(kti.locate(db, dec23.SOURCE, "2.15"))
            rows = kti.search_japanese(db, "意味的固定列では文法自体も固定される？", dec23.SOURCE)
            self.assertEqual(rows[0]["locator"]["label"], "def:evidence")
            self.assertIn("grammar itself may change", rows[0]["conclusion"])
            self.assertTrue(all(r["source"] == dec23.SOURCE for r in rows))

    def test_bilingual_roster_and_audit_boundary(self):
        rows = [json.loads(line) for line in (
            ROOT / "records/papers-13-dec23.jsonl").read_text().splitlines()]
        self.assertEqual(len(rows), 48)
        self.assertEqual(sum("printed_label" in r["locator"] for r in rows), 47)
        self.assertEqual(sum(r["status"] == "source_checked_locator" for r in rows), 4)
        self.assertTrue(all(r["edition"] == dec23.EDITION and "lean" not in r
                            and "/japanese/" in r["parallel_locator"]["path"] for r in rows))
