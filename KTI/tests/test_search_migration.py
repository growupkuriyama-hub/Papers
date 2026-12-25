"""Regression for scalar assumptions and persisted version-1 search indexes."""
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import kti


class SearchMigrationTests(unittest.TestCase):
    def test_fresh_record_and_legacy_fields(self):
        db = kti.connect(":memory:")
        self.addCleanup(db.close)
        list(kti.curated_index(db, ROOT / "records/papers-13-dec23.jsonl"))
        self.assertIn("th:main", {r["locator"]["label"] for r in
                      kti.search(db, "alphabet", "assumptions", source="paper-13-dec23")})
        items = [
            dict(id="legacy", heading="Lemma", assumptions=["finite monoid", "surjective"],
                 concepts=["typing"], formulas=["2^n"]),
            dict(id="scalar", heading="Theorem", assumptions="fixed alphabet", concepts="finite algebra"),
            dict(id="absent", heading="Example"),
        ]
        kti.update(db, "fixture", "r1", "hash", items)
        self.assertEqual([r["id"] for r in kti.search(db, "finite monoid", "assumptions")],
                         ["legacy"])
        self.assertEqual([r["id"] for r in kti.search(db, "alphabet", "assumptions", source="fixture")],
                         ["scalar"])
        self.assertEqual([r["id"] for r in kti.search(db, "finite algebra", "concepts")],
                         ["scalar"])

    def test_reopen_v1_preserves_payload_and_cached_metadata(self):
        for private in (False, True):
            with self.subTest(private=private), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "db.sqlite"
                db = kti.connect(path, private=private)
                item = dict(id="x", heading="Theorem", assumptions="fixed alphabet", formulas=["2^n"])
                kti.update(db, "s", "r", "same", [item])
                before = {table: db.execute(f"SELECT * FROM {table}").fetchall()
                          for table in ("locator", "formula", "source", "policy")}
                with db:
                    # Reproduce the exact old row and schema version; no re-import.
                    db.execute("UPDATE search SET assumptions=?", (" ".join(item["assumptions"]),))
                    db.execute("PRAGMA user_version=1")
                self.assertEqual(kti.search(db, "alphabet", "assumptions"), [])
                db.close()
                if private:
                    with self.assertRaisesRegex(ValueError, "policy differs"):
                        kti.connect(path)
                    with sqlite3.connect(path) as old:
                        self.assertEqual(old.execute("PRAGMA user_version").fetchone(), (1,))
                        self.assertEqual(old.execute("SELECT assumptions FROM search").fetchone(),
                                         (" ".join(item["assumptions"]),))
                for _ in range(2):
                    db = kti.connect(path, private=private)
                    self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (2,))
                    self.assertTrue(kti.cached(db, "s", "r", "same")["unchanged"])
                    self.assertEqual(kti.search(db, "alphabet", "assumptions"), [item])
                    self.assertEqual(kti.search_formula(db, "2^n"), [item])
                    for table, rows in before.items():
                        self.assertEqual(db.execute(f"SELECT * FROM {table}").fetchall(), rows)
                    db.close()

    def test_failed_migration_is_atomic(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "db.sqlite"
            db = kti.connect(path)
            kti.update(db, "s", "r", "hash", [dict(id="x", heading="Lemma")])
            with db:
                db.execute("UPDATE locator SET payload='not JSON'")
                db.execute("PRAGMA user_version=1")
            db.close()
            with self.assertRaises(json.JSONDecodeError):
                kti.connect(path)
            with sqlite3.connect(path) as old:
                self.assertEqual(old.execute("PRAGMA user_version").fetchone(), (1,))
                self.assertEqual(old.execute("SELECT heading FROM search").fetchone(), ("Lemma",))
