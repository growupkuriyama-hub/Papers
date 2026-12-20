import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_exposition as expo


class ExpositionTests(unittest.TestCase):
    def test_same_number_different_statement(self):
        with kti.connect(":memory:") as db:
            for track in ("dec19-audited", "formal-exposition"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{track}.jsonl"))
            for number, old_label, new_label in (
                    ("2.6", "th:main", "lem:nonadjacent"),
                    ("2.10", "cor:intrinsic", "ex:twotypings")):
                old, = kti.locate(db, "paper-13-dec19-audited", number)
                new, = kti.locate(db, expo.SOURCE, number)
                self.assertEqual(old["locator"]["label"], old_label)
                self.assertEqual(new["locator"]["label"], new_label)
                self.assertIn("lean", old)
                self.assertNotIn("lean", new)
            for label, number in [("th:main", "2.9"), ("cor:intrinsic", "2.15")]:
                current, = kti.locate(db, expo.SOURCE, label)
                self.assertEqual(current["locator"]["printed_label"], number)

    def test_later_sections_and_audit_boundary(self):
        def rows(track):
            return [json.loads(line) for line in (
                ROOT / "records" / f"papers-13-{track}.jsonl").read_text().splitlines()]
        old = rows("dec19-audited")
        new = rows("formal-exposition")
        self.assertEqual(len(new), 46)
        self.assertTrue(all(r["edition"] == expo.EDITION and "lean" not in r for r in new))
        def later(rows):
            return {r["locator"].get("label", r["heading"]): r["locator"]["printed_label"]
                    for r in rows if r["locator"].get("printed_label", "").split(".")[0]
                    in {"3", "4", "5", "6", "7", "8"}}
        self.assertEqual(later(old), later(new))
