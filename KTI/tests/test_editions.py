import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import editions
import kti


def claim(source, label, line=1):
    loc = dict(path="main.tex", end_path="main.tex", line=line, end_line=line, label=label)
    return kti.record(source, ("0" if source == "old" else "1")*40, "lemma", loc, label)


class EditionsTests(unittest.TestCase):
    def test_unchanged_statement_does_not_mark_new_proof_as_unchanged(self):
        statement = r"\begin{lemma}\label{x} Claim. \end{lemma}"
        old = statement + "\n" + r"\begin{proof} Test A. \end{proof}"
        new = statement + "\n" + r"\begin{proof} Test B. \end{proof}"
        r = editions.compare([claim("old", "x"), claim("new", "x")], "old", "new",
                             lambda rev, _: old if rev[0] == "0" else new)
        self.assertEqual(r["summary"], {"identical_bytes": 1})
        self.assertEqual(r["entries"][0]["adjacent_proof_body"], "different_bytes")

    def test_renamed_label_is_not_imputed_by_text_or_position(self):
        r = editions.compare([claim("old", "x"), claim("new", "y")], "old", "new",
                             lambda *_: self.fail("unmatched label read"))
        self.assertEqual(r["summary"], {"old_index_only": 1, "new_index_only": 1})

    def test_mask_used_for_locating_but_not_ignoring_byte_changes(self):
        def body(rev, _):
            return r"\begin{lemma}\label{x}\verb|" + rev[0] + r"|\end{lemma}"
        r = editions.compare([claim("old", "x"), claim("new", "x")], "old", "new", body)
        self.assertEqual(r["summary"], {"different_bytes": 1})

    def test_public_snapshot_summary_and_changed_proof_are_explicit(self):
        path = Path(__file__).resolve().parents[1] / "records" / "edition-13-bplus.json"
        r = json.loads(path.read_text())
        self.assertEqual(r["summary"], {"different_bytes": 2, "identical_bytes": 39,
                                        "new_index_only": 1, "old_index_only": 16})
        result = next(x for x in r["entries"] if x["label"] == "prop:degree")
        self.assertEqual((result["statement"], result["adjacent_proof_body"]),
                         ("identical_bytes", "different_bytes"))
