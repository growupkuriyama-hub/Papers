import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_exposition as expo


class Dec20Tests(unittest.TestCase):
    def test_geometry_has_same_label_but_distinct_source_anchor(self):
        with kti.connect(":memory:") as db:
            for track in ("formal-exposition", "dec20"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{track}.jsonl"))
            old, = kti.locate(db, expo.SOURCE, "2.5")
            new, = kti.locate(db, expo.DEC20_SOURCE, "2.5")
            self.assertEqual(old["locator"]["label"], "lem:geometry")
            self.assertEqual(new["locator"]["label"], "lem:geometry")
            self.assertNotEqual(old["id"], new["id"])
            self.assertEqual(old["edition"], expo.EDITION)
            self.assertEqual(new["edition"], expo.DEC20_EDITION)
            self.assertNotEqual(old["locator"]["line"], new["locator"]["line"])
            self.assertEqual(new["locator"]["line"], 499)
            measures, = kti.locate(db, expo.DEC20_SOURCE, "2.4")
            self.assertEqual(measures["locator"]["label"], "def:measures")
            for label, number, line in (
                    ("th:main", "2.9", 695), ("cor:intrinsic", "2.15", 917)):
                found, = kti.locate(db, expo.DEC20_SOURCE, number)
                self.assertEqual((found["locator"]["label"], found["locator"]["line"]),
                                 (label, line))

    def test_public_source_roster_and_audit_isolation(self):
        def rows(track):
            return [json.loads(line) for line in (
                ROOT / "records" / f"papers-13-{track}.jsonl").read_text().splitlines()]
        def roster(entries):
            return sorted((r["kind"], r["locator"].get("label", ""),
                           r["locator"].get("printed_label", "")) for r in entries)
        new = rows("dec20")
        self.assertEqual(roster(rows("formal-exposition")), roster(new))
        self.assertTrue(all(r["edition"] == expo.DEC20_EDITION and "lean" not in r
                            for r in new))
