import json
from pathlib import Path
import sys
import unittest
from contextlib import closing
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_cp325 as cp

class CP325Tests(unittest.TestCase):
    def test_edition_isolation(self):
        with closing(kti.connect(":memory:")) as db:
            for key in ("dec26", "dec27", "cp325"):
                list(kti.curated_index(db, ROOT / "records" / f"papers-13-{key}.jsonl"))
            r, = kti.locate(db, cp.SOURCE, "3.10")
            self.assertEqual(r["locator"]["label"], "prop:reduced")
            self.assertEqual(r["lean"]["proof_commit"], cp.PROOF)
            self.assertEqual(r["lean"]["audited_source"], cp.EDITION)
            self.assertEqual(kti.locate(db, "paper-13-dec26", "3.10")[0]["locator"]["label"], "lem:texts")
            self.assertNotIn("lean", kti.locate(db, "paper-13-dec27", "3.10")[0])
            self.assertFalse(kti.locate(db,cp.SOURCE,"prop:secondhole"))
            self.assertIn("6b", kti.locate(db,cp.SOURCE,"lem:fewsites")[0]["lean"]["scope"])

    def test_inventory(self):
        rows = [json.loads(s) for s in (ROOT / "records/papers-13-cp325.jsonl").read_text().splitlines()]
        self.assertEqual(len(rows), 40)
        self.assertEqual(len({r["locator"]["printed_label"] for r in rows}), 40)
        self.assertEqual(sum("lean" in r for r in rows), 31)
        for r in rows:
            self.assertEqual(r["edition"], cp.EDITION)
            self.assertEqual("lean" in r, r["kind"] in cp.MATH)
        with self.assertRaisesRegex(ValueError, "bilingual"):
            cp.bind([], "", "", {"a":"b"}, {"a":"c"})
        with self.assertRaisesRegex(ValueError, "pins"):
            blobs = {str(i): str(i) for i in range(18)}
            cp.bind([], "", "", blobs, blobs)
