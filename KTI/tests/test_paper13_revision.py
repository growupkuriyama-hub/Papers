from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import kti
from paper13_revision import EDITION, SOURCE


class Paper13Revision(unittest.TestCase):
    def test_exact_edition_lookup_does_not_carry_the_old_audit(self):
        records = Path(__file__).resolve().parents[1] / "records"
        db = kti.connect(":memory:")
        self.addCleanup(db.close)
        for name in ("stage9", "dec17-revision"):
            list(kti.curated_index(db, records / f"papers-13-{name}.jsonl"))

        old = "paper-13-stage9"
        cases = [(SOURCE, "4.3", "lem:savings"), (old, "4.3", "lem:move"),
                 (SOURCE, "3.7", "th:boolean"), (old, "8.1", "th:boolean"),
                 (SOURCE, "2.6", "th:main"), (old, "2.6", "th:main")]
        for source, number, label in cases:
            with self.subTest(source=source, number=number):
                row, = kti.locate(db, source, number)
                self.assertEqual(row["locator"]["label"], label)
                self.assertEqual(kti.locate(db, source, label), [row])
                self.assertEqual("lean" in row, source == old)
                if source == SOURCE:
                    self.assertEqual(row["edition"], EDITION)
                    self.assertEqual(row["numbering_provenance"]["edition"], EDITION)
        for gone in ("lem:move", "cor:cap", "eq:movepow", "cor:labels"):
            self.assertEqual(kti.locate(db, SOURCE, gone), [])
        self.assertTrue(kti.locate(db, old, "cor:cap"))
