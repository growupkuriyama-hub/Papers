import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import kti
import links

REV = "0" * 40
TEX = r"""\begin{lemma}\label{target}
Base.
\end{lemma}
\begin{theorem}\label{origin}
See \cref{target,sec:outside}.
\end{theorem}
% \ref{target} is not evidence.
\begin{proof}
See \autoref{target} and \verb|\ref{target}|.
\begin{proof}[Subproof]
See \ref{target}.
\end{proof}
Use \ref*{target}.
\end{proof}
See \ref{target} in unassociated prose.
"""


def node(kind, label, start, end, source="paper-test"):
    loc = dict(path="main.tex", end_path="main.tex", line=start, end_line=end, label=label)
    return kti.record(source, REV, kind, loc, label)


class TestLinks(unittest.TestCase):
    def test_graph_links_anchored_statement_and_adjacent_proof_only(self):
        rows = [node("lemma", "target", 1, 3),
                node("lemma", "target", 1, 3, source="paper-other"),
                node("theorem", "origin", 4, 6)]
        edge, = links.graph(rows, lambda rev, path: links.stripped(TEX))[0]
        self.assertEqual((edge["from"], edge["to"]), (rows[2]["id"], rows[0]["id"]))
        self.assertEqual([e["line"] for e in edge["evidence"]], [5, 9, 11, 13])
        self.assertEqual(edge["relation"], "explicit_tex_reference")
        self.assertEqual([e["section"] for e in edge["evidence"]],
                         ["statement", "adjacent_proof", "adjacent_proof", "adjacent_proof"])

    def test_committed_public_graph_has_only_same_edition_edges(self):
        root = Path(__file__).resolve().parents[1] / "records"
        rows = {r["id"]: r for r in links.read_records(sorted(root.glob("papers-*.jsonl")))}
        edges = [json.loads(line) for path in sorted(root.glob("tex-links*.jsonl"))
                 for line in path.read_text().splitlines()]
        self.assertEqual(len(rows), 329)
        self.assertEqual(len(edges), 222)
        self.assertEqual(len({(e["from"], e["to"]) for e in edges}), len(edges))
        for e in edges:
            self.assertEqual(e["relation"], "explicit_tex_reference")
            for end in ("from", "to"):
                node = rows[e[end]]
                self.assertEqual(node["source"], e["source"])
                self.assertEqual(node["edition"], e["edition"])
                self.assertEqual(node["locator"].get("label"), e[f"{end}_label"])
            self.assertTrue(e["evidence"])
        current = [r for r in rows.values() if r["source"] == "paper-13-bplus"]
        self.assertEqual(len(current), 44)
        self.assertEqual(sum(r["status"] == "source_checked_locator" for r in current), 3)
        self.assertFalse(any("lean" in r for r in current))

    def test_only_immediately_adjacent_proof_is_associated(self):
        tex = TEX.replace("% \\ref{target} is not evidence.", "Some surrounding prose.")
        rows = [node("lemma", "target", 1, 3), node("theorem", "origin", 4, 6)]
        edge, = links.graph(rows, lambda rev, path: links.stripped(tex))[0]
        self.assertEqual([e["line"] for e in edge["evidence"]], [5])

    def test_validation_rejects_forged_id_duplicate_and_stale_line(self):
        row = node("lemma", "target", 1, 3)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "rows.jsonl"
            p.write_text(json.dumps(row) + "\n")
            self.assertEqual(links.read_records([p]), [row])
            with self.assertRaisesRegex(ValueError, "duplicate record ID"):
                links.read_records([p, p])
            p.write_text(json.dumps(row | {"id": "forged"}))
            with self.assertRaisesRegex(ValueError, "bad or duplicate"):
                links.read_records([p])
        with self.assertRaisesRegex(ValueError, "does not start"):
            links.graph([node("lemma", "target", 2, 3)], lambda rev, path: TEX)

    def test_masks_literal_environments_and_comments_without_line_shift(self):
        s = "\\begin{verbatim}\n\\ref{x}\n\\end{verbatim}\n" + r"\% \ref{a} % \ref{b}" + "\n"
        t = links.stripped(s)
        self.assertEqual(len(t), len(s))
        self.assertEqual(t.count("\n"), s.count("\n"))
        self.assertEqual(links.REF.findall(t), ["a"])


if __name__ == "__main__":
    unittest.main()
