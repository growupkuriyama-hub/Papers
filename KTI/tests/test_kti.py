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
        with self.assertRaises(ValueError):
            kti.pdf_index(self.db, f, "REF-X", "0"*64, "paper.pdf")
        with patch("kti.subprocess.run") as run:
            run.return_value.stdout = b"Theorem 3.1. private-source-secret\f\f"
            result = kti.pdf_index(self.db, f, "REF-X", kti.digest(f.read_bytes()), "paper.pdf")
            self.assertEqual((result["records"], result["no_text_pages"]), (1, [2]))
        r, = kti.search(self.db, "theorem")
        self.assertEqual(r["locator"]["pdf_page"], 1)
        self.assertNotIn("private-source-secret", "\n".join(self.db.iterdump()))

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
