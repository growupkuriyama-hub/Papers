from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import kti


class JapaneseTests(unittest.TestCase):
    def test_scoped_character_search(self):
        with tempfile.TemporaryDirectory() as folder, kti.connect(":memory:") as db:
            root = Path(folder)
            (root / "main.tex").write_text(
                "\\begin{definition}[意味的固定列]\\label{def:x}\nX\n\\end{definition}\n"
                "\\begin{definition}[有限半群]\\label{def:y}\nY\n\\end{definition}\n")
            for source in ("current", "older"):
                kti.tex_index(db, root, "main.tex", source, source)
            hits = kti.search_japanese(db, "意味的固定列では何が固定される？", "current")
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["locator"]["label"], "def:x")
            self.assertEqual(hits[0]["source"], "current")
            self.assertEqual(kti.search_japanese(db, "琉球料理", "current"), [])
            self.assertEqual(kti.search_japanese(db, "English only", "current"), [])
            self.assertEqual(kti.search_japanese(db, "有", "current"), [])
            self.assertEqual(kti.japanese_bigrams("ＡＢ　文法？言語"), {"文法", "言語"})
            with self.assertRaisesRegex(ValueError, "explicit source"):
                kti.search_japanese(db, "固定列", None)
