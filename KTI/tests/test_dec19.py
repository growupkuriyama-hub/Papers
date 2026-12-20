import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_dec19 as audited


class Dec19AuditTests(unittest.TestCase):
    def test_number_and_audit_stay_on_their_pinned_editions(self):
        with kti.connect(":memory:") as db:
            for key in ("stage9", "dec17-revision", "dec19-audited"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{key}.jsonl"))
            old, = kti.locate(db, "paper-13-stage9", "4.3")
            editorial, = kti.locate(db, "paper-13-dec17-revision", "4.3")
            current, = kti.locate(db, audited.SOURCE, "4.3")
            self.assertEqual(old["locator"]["label"], "lem:move")
            self.assertEqual(editorial["locator"]["label"], "lem:savings")
            self.assertNotIn("lean", editorial)
            self.assertEqual(current["locator"]["label"], "lem:savings")
            self.assertEqual(current["edition"], audited.EDITION)
            self.assertEqual(current["lean"]["verified_baseline"], audited.AUDIT)
            self.assertEqual(current["numbering_provenance"]["edition"], audited.AUDIT)

    def test_audit_does_not_claim_examples_or_definitions(self):
        rows = [json.loads(line) for line in (
            ROOT / "records/papers-13-dec19-audited.jsonl").read_text().splitlines()]
        self.assertEqual(len({r["id"] for r in rows}), 42)
        linked = [r for r in rows if "lean" in r]
        self.assertEqual(len(linked), 34)
        self.assertTrue(all(r["kind"] in audited.KINDS and
                            r["edition"] == audited.EDITION and
                            r["lean"]["coverage"] == audited.COVERAGE
                            for r in linked))
