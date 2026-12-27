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
        self.assertTrue(all(r["edition"]==EDITION and "/japanese/" in r["parallel_locator"]["path"] for r in rows))
        mapped = {r["locator"]["label"]:r["lean"] for r in rows if "lean" in r}
        self.assertEqual(set(mapped), {"lem:short", "lem:fewsites", "lem:powerbound"})
        self.assertEqual(mapped["lem:fewsites"]["witnesses"], ["four_edge_paths"])
        self.assertIn("6B", mapped["lem:fewsites"]["scope"])

    def test_cp323_binding_rejects_wrong_source_and_stale_witness(self):
        from copy import deepcopy
        from cp323_mapping import bind, AUDITED_SOURCE, PROOF_COMMIT, RUN, TARGETS
        rows = [json.loads(line) for line in (ROOT/"records/papers-13-dec26.jsonl").read_text().splitlines()]
        for r in rows:
            r.pop("lean",None)
        lines=[AUDITED_SOURCE]+[""]*62
        for label,(number,line,names,_) in TARGETS.items():
            lines[line-1]=f"| {number} | `{label}` | "+" ".join(f"`{n}`" for n in names)+" |"
        coverage="\n".join(lines)
        report=f"{AUDITED_SOURCE} {PROOF_COMMIT} {RUN}"
        hashes={f"file{i}":str(i) for i in range(18)}
        with self.assertRaisesRegex(ValueError,"differs"):
            bind(deepcopy(rows),coverage,report,hashes,dict(hashes,file0="wrong"))
        with self.assertRaisesRegex(ValueError,"incorrect audit"):
            bind(deepcopy(rows),coverage,report.replace(PROOF_COMMIT,"wrong"),hashes,hashes)
        with self.assertRaisesRegex(ValueError,"stale audit witness"):
            bind(deepcopy(rows),coverage.replace("four_edge_paths","old_few_places"),report,hashes,hashes)
        wrong=deepcopy(rows); wrong[0]["edition"]="wrong"
        with self.assertRaisesRegex(ValueError,"wrong edition"):
            bind(wrong,coverage,report,hashes,hashes)
        self.assertEqual(sum("lean" in r for r in bind(rows,coverage,report,hashes,hashes)),3)
