import json
from pathlib import Path
import unittest
import sys
from contextlib import closing
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import kti
from paper13_dec27 import SOURCE, EDITION

class Dec27Tests(unittest.TestCase):
    def test_new_entry_and_renumbered_operator(self):
        with closing(kti.connect(":memory:")) as db:
            for edition in ("dec26","dec27"):
                list(kti.curated_index(db,ROOT/"records"/f"papers-13-{edition}.jsonl"))
            r,=kti.locate(db,SOURCE,"5.6")
            self.assertEqual(r["locator"]["label"],"prop:secondhole")
            self.assertEqual((r["locator"]["line"],r["parallel_locator"]["line"]),(326,195))
            self.assertFalse(kti.locate(db,"paper-13-dec26","prop:secondhole"))
            self.assertEqual(kti.locate(db,SOURCE,"3.10")[0]["locator"]["label"],"prop:reduced")
            self.assertEqual(kti.locate(db,"paper-13-dec26","3.10")[0]["locator"]["label"],"lem:texts")
            self.assertEqual(kti.search_japanese(db,"二穴条件で等しい長さの二つのブロックはどうなるか",SOURCE)[0]["id"],r["id"])

    def test_inventory_and_audit_boundary(self):
        rows=[json.loads(line) for line in (ROOT/"records/papers-13-dec27.jsonl").read_text().splitlines()]
        self.assertEqual(len(rows),41)
        self.assertEqual(len({r["locator"]["printed_label"] for r in rows}),41)
        self.assertEqual(sum(r["status"]=="source_checked_locator" for r in rows),3)
        self.assertTrue(all(r["edition"]==EDITION and "lean" not in r for r in rows))
