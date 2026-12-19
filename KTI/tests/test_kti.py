import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import kti


class IndexTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.db = kti.connect(":memory:")
        self.addCleanup(self.db.close)

    def test_tex_nested_input_location_and_increment(self):
        (self.root / "main.tex").write_text("% \\begin{theorem} fake\n\\input{part}\n")
        part = self.root / "part.tex"
        part.write_text("\\begin{lemma}[Finite semigroup]\\label{lem:demo}\nx\n\\end{lemma}\n")
        first = kti.tex_index(self.db, self.root, "main.tex", "sample", "frozen")
        self.assertEqual(first["records"], 1)
        r, = kti.search(self.db, "finite semigroup", "heading")
        self.assertEqual((r["locator"]["path"], r["locator"]["line"]), ("part.tex", 1))
        self.assertTrue(kti.tex_index(self.db, self.root, "main.tex", "sample", "frozen")["unchanged"])
        part.write_text("\n" + part.read_text())
        kti.tex_index(self.db, self.root, "main.tex", "sample", "new")
        new, = kti.search(self.db, "finite semigroup")
        self.assertEqual((new["locator"]["line"], new["id"]), (2, r["id"]))

    def test_pdf_hash_and_no_raw_text(self):
        f = self.root / "demo.pdf"
        f.write_bytes(b"fixture")
        checksum = kti.digest(f.read_bytes())
        with self.assertRaisesRegex(ValueError, "private database"):
            kti.pdf_index(self.db, f, "REF-X", checksum, "paper.pdf")
        db = kti.connect(":memory:", private=True)
        self.addCleanup(db.close)
        with patch("kti.subprocess.run") as run:
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                kti.pdf_index(db, f, "REF-X", "0"*64, "paper.pdf")
            run.assert_not_called()
            run.return_value.stdout = self.pdf_xml().replace(b"secret", b"secret\x02")
            result = kti.pdf_index(db, f, "REF-X", checksum, "paper.pdf")
            self.assertEqual((result["records"], result["no_text_pages"]), (3, [2]))
            self.assertEqual(result["xml_replaced_controls"], 1)
            self.assertEqual(run.call_args.kwargs["input"], b"fixture")
            self.assertTrue(kti.pdf_index(db, f, "REF-X", checksum, "paper.pdf")["unchanged"])
            self.assertEqual(run.call_count, 1)
        r, = kti.search(db, "theorem")
        self.assertEqual(r["locator"]["pdf_page"], 1)
        self.assertEqual(r["locator"]["line_span"], 2)
        self.assertNotIn("private-source-secret", "\n".join(db.iterdump()))

    def test_private_pdf_counts_keep_aliases_separate_after_reopen(self):
        path = self.root / "private.sqlite"
        pdf = self.root / "fixture.pdf"
        pdf.write_bytes(b"fixture")
        checksum = kti.digest(pdf.read_bytes())
        with self.assertRaisesRegex(ValueError, "private database"):
            kti.pdf_counts(self.db)
        db = kti.connect(path, private=True)
        with patch("kti.subprocess.run") as run:
            run.return_value.stdout = self.pdf_xml()
            for key in ("source-a", "source-b"):
                kti.pdf_index(db, pdf, key, checksum, "fixture.pdf")
        db.close()

        db = kti.connect(path, private=True)
        self.addCleanup(db.close)
        with patch("kti.subprocess.run") as run:
            self.assertTrue(kti.pdf_index(db, pdf, "source-a", checksum,
                                          "fixture.pdf")["unchanged"])
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                kti.pdf_index(db, pdf, "source-a", "0" * 64, "fixture.pdf")
            run.assert_not_called()
        kti.update(db, "public-like", "draft", "test", [])
        self.assertEqual(kti.pdf_counts(db), {
            "indexed_pdf_source_keys": 2, "distinct_pdf_hashes": 1,
            "extra_alias_keys": 1, "locator_rows": 6,
            "page_observations": 4, "textless_page_observations": 2,
            "source_keys_with_noncurrent_extractor": 0,
        })

    @staticmethod
    def pdf_xml():
        def line(x, y, *words):
            return (f'<line xMin="{x}" yMin="{y}" xMax="{x+70}" yMax="{y+10}">'
                    + ''.join(f'<word>{w}</word>' for w in words) + '</line>')
        def block(*lines):
            return '<block>' + ''.join(lines) + '</block>'
        return ('<html xmlns="http://www.w3.org/1999/xhtml"><body><doc>'
                '<page><flow>'
                + block(line(20, 20, "Theorem"), line(20, 31, "3.1.", "private-source-secret"),
                        line(20, 42, "Lemma", "4.2:"), line(20, 53, "Definition"),
                        line(20, 100, "6.2."), line(20, 112, "Observation"))
                + block(line(240, 20, "2.1"), line(240, 31, "Example", "A.2"))
                + '</flow></page><page/></doc></body></html>').encode()

    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is optional")
    def test_catalog_selection_is_bounded_and_unknown_id_is_rejected(self):
        catalog = self.root / "catalog.yaml"
        # JSON is valid YAML; avoid a separate dependency to write this fixture.
        catalog.write_text('{"papers":[{"id":"A","pdf_path":"a","sha256":"1"},'
                           '{"id":"B","pdf_path":"b","sha256":"2"}]}')
        with patch("kti.pdf_index") as index:
            list(kti.catalog_index(self.db, self.root, catalog, ["B", "A"], limit=1))
            self.assertEqual(index.call_args.args[2], "A")
            with self.assertRaisesRegex(ValueError, "unknown catalog IDs"):
                list(kti.catalog_index(self.db, self.root, catalog, ["C"]))
            self.assertEqual(index.call_count, 1)

    def test_additional_public_snapshot(self):
        path = Path(__file__).resolve().parents[1] / "records/papers-02v5-09-11-12.jsonl"
        result = list(kti.curated_index(self.db, path))
        self.assertEqual({row["source"] for row in result},
                         {"paper-02-v5", "paper-09", "paper-11", "paper-12"})
        self.assertEqual(sum(row["records"] for row in result), 98)
        self.assertEqual(self.db.execute(
            "SELECT count(*) FROM locator WHERE json_extract(payload, '$.status') = ?",
            ("source_checked_locator",)).fetchone()[0], 9)

    def test_curated_formula_and_broad_text_search(self):
        file = Path(__file__).resolve().parents[1] / "records/papers-02v5-09-11-12.jsonl"
        list(kti.curated_index(self.db, file))
        labels = lambda rows: {r["locator"]["label"] for r in rows}
        self.assertEqual(labels(kti.search_formula(self.db, "2ⁿ", "paper-09")),
                         {"thm:qdl-short-orders", "thm:qdl-matched-fold"})
        self.assertFalse(kti.search_formula(self.db, "2ⁿ", "paper-12"))
        self.assertFalse(kti.search_formula(self.db, "2ₙ"))
        self.assertFalse(kti.search_formula(self.db, "2^{n+1}"))
        self.assertNotEqual(kti.formula_key(r"\Omega x"), kti.formula_key(r"\Omegax"))
        self.assertFalse(kti.search(self.db, "unmatched Parikh", source="paper-12"))
        self.assertEqual(labels(kti.search(self.db, "unmatched Parikh", match="any",
                                           source="paper-12")), {"th:test"})

    def test_alphabetic_heading_is_not_an_ordinary_inline_reference(self):
        self.assertEqual(kti.PDF.match("Theorem A (Main result)").groups(), ("Theorem", "A"))
        self.assertEqual(kti.PDF.match("Theorem B. Let x").groups(), ("Theorem", "B"))
        self.assertIsNone(kti.PDF.match("Theorem A implies the claim"))
        self.assertIsNone(kti.PDF.match("Theorem a: reference"))

    def test_private_policy(self):
        f = self.root / "private.sqlite"
        kti.connect(str(f), private=True).close()
        self.assertEqual(f.stat().st_mode & 0o777, 0o600)
        with self.assertRaises(ValueError):
            kti.connect(str(f))

    def test_public_snapshot_and_field_search(self):
        x = Path(__file__).resolve().parents[1] / "records/papers-01-13.jsonl"
        rows = list(kti.curated_index(self.db, x))
        self.assertEqual(sum(r["records"] for r in rows), 101)
        r, = kti.search(self.db, "minimum image size", "conclusion")
        self.assertEqual(r["locator"]["label"], "lem:minimal")
        self.assertEqual(kti.search(self.db, ' " * '), [])

    def test_containment(self):
        with self.assertRaises(ValueError):
            kti.checked_path(self.root, "../escape.tex")


if __name__ == "__main__":
    unittest.main()
