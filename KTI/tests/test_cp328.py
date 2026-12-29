import json
from pathlib import Path
import sys
import unittest
from contextlib import closing
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti
import paper13_cp328 as cp

class CP328Tests(unittest.TestCase):
    def test_number_collisions(self):
        with closing(kti.connect(":memory:")) as db:
            for key in ("cp325","cp328","dec29"):
                list(kti.curated_index(db, ROOT/"records"/f"papers-13-{key}.jsonl"))
            old, = kti.locate(db, "paper-13-cp325", "2.7")
            self.assertEqual(old["locator"]["label"], "def:patterns")
            r, = kti.locate(db, cp.SOURCE, "2.7")
            self.assertEqual(r["locator"]["label"], "th:main")
            self.assertIn("General.evidence_upper", r["lean"]["scope"])
            self.assertEqual(r["lean"]["proof_commit"], cp.PROOF)
            witness, = kti.locate(db, cp.SOURCE, "3.5")
            self.assertIn("empty components", witness["lean"]["scope"])
            self.assertEqual(kti.locate(db,cp.SOURCE,"3.7")[0]["locator"]["label"],"prop:ordinary")
            self.assertEqual(kti.locate(db,"paper-13-dec29","3.7")[0]["locator"]["label"],"lem:binary")
            self.assertFalse(kti.locate(db,"paper-13-dec29","prop:ordinary"))
            self.assertNotIn("lean",kti.locate(db,"paper-13-dec29","2.7")[0])
            self.assertFalse(kti.locate(db,cp.SOURCE,"8.3"))

    def test_inventory(self):
        rows=[json.loads(s) for s in (ROOT/"records/papers-13-cp328.jsonl").read_text().splitlines()]
        self.assertEqual(len(rows),41)
        self.assertEqual(len({r["locator"]["printed_label"] for r in rows}),41)
        self.assertEqual(sum("lean" in r for r in rows),32)
        self.assertTrue(all(r["edition"]==cp.EDITION and ("lean" in r)==(r["kind"] in cp.MATH) for r in rows))
        with self.assertRaisesRegex(ValueError,"bilingual"):
            cp.bind([],"","",{"a":"b"},{"a":"c"})
        with self.assertRaisesRegex(ValueError,"pins"):
            blobs={str(i):str(i) for i in range(20)}
            cp.bind([],"","",blobs,blobs)
        later=[json.loads(s) for s in (ROOT/"records/papers-13-dec29.jsonl").read_text().splitlines()]
        self.assertEqual(len(later),40)
        self.assertFalse(any("lean" in r for r in later))
