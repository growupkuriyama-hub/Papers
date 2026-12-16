import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import stage9_snapshot as stage9


class Stage9Tests(unittest.TestCase):
    def rows(self):
        path = ROOT / "records" / "papers-13-stage9.jsonl"
        return [json.loads(line) for line in path.read_text().splitlines()]

    def test_audit_is_linked_only_to_mathematical_statements(self):
        rows = self.rows()
        self.assertEqual(len(rows), 44)
        self.assertEqual(len({row["id"] for row in rows}), 44)
        linked = [row for row in rows if "lean" in row]
        self.assertEqual(len(linked), 37)
        self.assertTrue(all(row["kind"] in stage9.KINDS for row in linked))
        self.assertTrue(all(row["lean"]["verified_baseline"] == stage9.AUDIT
                            for row in linked))
        by_label = {row["locator"].get("label"): row for row in rows}
        self.assertEqual(by_label["lem:fewsites"]["lean"]["statement_number"], "5.4")
        self.assertNotIn("prop:graph", by_label)

    def test_rejects_old_edition(self):
        rows = self.rows()
        rows[0]["edition"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "frozen Stage 9"):
            stage9.bind(rows, "")
