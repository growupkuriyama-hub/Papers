#!/usr/bin/env python3
"""KTI: offline locator index; private primary text is never persisted."""
import argparse
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import unicodedata
from pathlib import Path, PurePosixPath

VERSION = 1
KINDS = "theorem lemma proposition corollary definition fact claim property observation counterexample algorithm conjecture problem remark example"
TEX = re.compile(r"\\begin\{(" + "|".join(KINDS.split()) + r")\*?\}(?:\s*\[([^\]\n]{1,200})\])?|\\end\{(" + "|".join(KINDS.split()) + r")\*?\}|\\label\{([^{}\n]+)\}|\\(?:input|include)\{([^{}\n]+)\}")
PDF = re.compile(r"^\s*((?:" + "|".join(KINDS.split()) + r")s?)\s+(\d+(?:[.\-–]\d+)*|[A-Z](?:\.\d+)+)(?:[.):\s]|$)", re.I)
SCHEMA = """
CREATE TABLE IF NOT EXISTS policy(visibility TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS source(key TEXT PRIMARY KEY, revision TEXT, checksum TEXT, stats TEXT);
CREATE TABLE IF NOT EXISTS locator(id TEXT PRIMARY KEY, source_key TEXT NOT NULL, payload TEXT NOT NULL);
CREATE VIRTUAL TABLE IF NOT EXISTS search USING fts5(id UNINDEXED, source_key UNINDEXED,
    heading, statement, assumptions, conclusion, concepts, tokenize='unicode61 remove_diacritics 2');
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_path(root, rel):
    path = (root / rel).resolve()
    if PurePosixPath(rel).is_absolute() or not path.is_relative_to(root):
        raise ValueError(f"path escapes root: {rel}")
    return path


def record(key, revision, kind, loc, identity, heading="", status="candidate"):
    logical_id = "KTI-" + digest(f"{key}\0{identity}".encode())[:24]
    return dict(id=logical_id, edition=revision, source=key, kind=kind,
                heading=heading, status=status, locator=loc)


def connect(path, private=False):
    if private and path != ":memory:":
        fd = os.open(path, os.O_CREAT | os.O_NOFOLLOW | os.O_WRONLY, 0o600)
        try:
            if (os.fstat(fd).st_mode & 0o077) != 0:
                raise ValueError("private database must already have mode 0600")
        finally:
            os.close(fd)
    db = sqlite3.connect(path)
    version = db.execute("PRAGMA user_version").fetchone()[0]
    if version not in (0, VERSION):
        raise ValueError(f"unsupported database version {version}; rebuild from sources")
    db.executescript(SCHEMA)
    db.execute(f"PRAGMA user_version={VERSION}")
    mode = "private" if private else "public"
    with db:
        prev = db.execute("SELECT visibility FROM policy LIMIT 1").fetchone()
        if prev and prev[0] != mode:
            raise ValueError("database policy differs; use a separate database")
        if not prev:
            db.execute("INSERT INTO policy VALUES (?)", (mode,))
    return db


def cached(db, key, rev, checksum):
    row = db.execute("SELECT stats FROM source WHERE key=? AND revision=? AND checksum=?",
                     (key, rev, checksum)).fetchone()
    return json.loads(row[0]) | {"unchanged": True} if row else None


def update(db, key, rev, checksum, items, **stats):
    stats = {"source": key, "records": len(items), **stats}
    with db:
        for table in ("search", "locator"):
            db.execute(f"DELETE FROM {table} WHERE source_key=?", (key,))
        for item in items:
            db.execute("INSERT INTO locator VALUES (?,?,?)",
                       (item["id"], key, json.dumps(item, ensure_ascii=False)))
            db.execute("INSERT INTO search VALUES (?,?,?,?,?,?,?)", (
                item["id"], key, item["heading"], item.get("statement", ""),
                " ".join(item.get("assumptions", [])), item.get("conclusion", ""),
                " ".join(item.get("concepts", []))))
        db.execute("INSERT OR REPLACE INTO source VALUES (?,?,?,?)",
                   (key, rev, checksum, json.dumps(stats)))
    return stats


def tex_index(db, root, main, key, rev):
    seen, hashes, items, pending, skipped = set(), {}, [], [], []
    def walk(rel):
        path = checked_path(root, rel)
        canonical = path.relative_to(root).as_posix()
        if canonical in seen:
            return
        seen.add(canonical)
        if not path.is_file():
            skipped.append(canonical)
            return
        data = path.read_bytes()
        hashes[canonical] = digest(data)
        src = data.decode("utf-8")
        # Preserve line numbers and ignore unescaped comments.
        src = re.sub(r"(?m)(?<!\\)%.+$", "", src)
        pos, row = 0, 1
        for m in TEX.finditer(src):
            row += src.count("\n", pos, m.start())
            pos = m.start()
            start, caption, end, label, include = m.groups()
            if include:
                inc = Path(include)
                if not inc.suffix:
                    inc = inc.with_suffix(".tex")
                # TeX normally resolves inputs from the entrypoint directory.
                callee = (Path(main).parent / inc)
                if not checked_path(root, callee.as_posix()).is_file():
                    callee = path.parent.relative_to(root) / inc
                walk(callee.as_posix())
            elif start:
                loc = {"path": canonical, "line": row}
                pending.append((start, loc, caption or ""))
            elif label and pending:
                pending[-1][1].setdefault("label", label)
            elif end and pending and pending[-1][0] == end:
                kind, loc, title = pending.pop()
                loc.update(end_path=canonical, end_line=row)
                ident = loc.get("label", f"{loc['path']}:{loc['line']}")
                items.append(record(key, rev, kind, loc, ident,
                                    f"{kind} {title} {loc.get('label','')}".strip()))
    walk(main)
    skipped.extend(f"unclosed {loc['path']}:{loc['line']}" for _, loc, _ in pending)
    checksum = digest(json.dumps(hashes, sort_keys=True).encode())
    return cached(db, key, rev, checksum) or update(
        db, key, rev, checksum, items, files=len(hashes), skipped=skipped)


def pdf_index(db, file, key, expected, locator_path):
    checksum = digest(file.read_bytes())
    if checksum != expected.lower():
        raise ValueError(f"{key}: PDF SHA-256 mismatch")
    old = cached(db, key, checksum, checksum)
    if old is not None:
        return old
    text = subprocess.run(["pdftotext", "-layout", str(file.resolve()), "-"],
                          check=True, capture_output=True).stdout.decode("utf-8")
    pages = text.split("\f")
    if pages and not pages[-1]:
        pages.pop()
    items, empty = [], []
    for page, content in enumerate(pages, 1):
        if not content.strip():
            empty.append(page)
        for line, value in enumerate(content.splitlines(), 1):
            m = PDF.match(value)
            if not m:
                continue
            kind, number = m.groups()
            loc = dict(path=locator_path, pdf_page=page, text_line=line, printed_label=number,
                       sha256=checksum)
            items.append(record(key, checksum, kind.lower(), loc, f"{page}:{line}:{kind}:{number}",
                                f"{kind} {number}"))
    return update(db, key, checksum, checksum, items, pages=len(pages), no_text_pages=empty,
                  private=True, raw_text_saved=False)


def catalog_index(db, root, catalog):
    import yaml
    entries = yaml.safe_load(catalog.read_text())["papers"]
    for e in entries:
        try:
            yield pdf_index(db, checked_path(root, e["pdf_path"]), e["id"], e["sha256"], e["pdf_path"])
        except (OSError, ValueError, subprocess.CalledProcessError) as exc:
            yield {"source": e["id"], "status": "not_processed", "reason": type(exc).__name__}


def curated_index(db, path):
    raw = path.read_bytes()
    grouped = {}
    for line in raw.decode().splitlines():
        if line.strip():
            row = json.loads(line)
            grouped.setdefault((row["source"], row["edition"]), []).append(row)
    if len({key for key, _ in grouped}) != len(grouped):
        raise ValueError("one active edition per source key; use distinct keys for frozen editions")
    for (key, rev), items in grouped.items():
        yield update(db, key, rev, digest(raw), items, curated=True)


def search(db, query, field=None, limit=10):
    terms = re.findall(r"[^\W_]+", unicodedata.normalize("NFKC", query), re.UNICODE)
    if not terms:
        return []
    if field not in (None, "heading", "statement", "assumptions", "conclusion", "concepts"):
        raise ValueError("unknown search field")
    expr = " AND ".join(f'"{t}"' for t in terms[:30])
    if field:
        expr = f"{field}: ({expr})"
    rows = db.execute("""SELECT l.payload FROM search JOIN locator l ON search.id=l.id
        WHERE search MATCH ? ORDER BY bm25(search,0,0,6,3,3,3,2), search.id LIMIT ?""",
        (expr, max(1, min(50, limit)))).fetchall()
    return [json.loads(r[0]) for r in rows]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--db", required=True)
    p.add_argument("--private", action="store_true", help="explicit private-index mode")
    sub = p.add_subparsers(dest="op", required=True)
    t = sub.add_parser("tex")
    for param in ("root", "main", "source", "edition"):
        t.add_argument(param)
    f = sub.add_parser("pdf")
    for param in ("file", "source", "sha256", "locator"):
        f.add_argument(param)
    b = sub.add_parser("catalog")
    b.add_argument("root")
    b.add_argument("catalog")
    c = sub.add_parser("curated")
    c.add_argument("file")
    s = sub.add_parser("search")
    s.add_argument("query")
    s.add_argument("--field", choices=["heading", "statement", "assumptions", "conclusion", "concepts"])
    s.add_argument("--limit", type=int, default=10)
    g = sub.add_parser("get")
    g.add_argument("id")
    sub.add_parser("stats")
    a = p.parse_args()
    if a.op in ("pdf", "catalog") and not a.private:
        p.error("PDF ingestion requires --private and a separate local database")
    db = connect(a.db, a.private)
    if a.op == "tex":
        result = tex_index(db, Path(a.root).resolve(), a.main, a.source, a.edition)
    elif a.op == "pdf":
        result = pdf_index(db, Path(a.file), a.source, a.sha256, a.locator)
    elif a.op == "catalog":
        result = list(catalog_index(db, Path(a.root).resolve(), Path(a.catalog)))
    elif a.op == "curated":
        result = list(curated_index(db, Path(a.file)))
    elif a.op == "search":
        result = [{k: v for k, v in item.items() if k not in
                   ("statement", "assumptions", "conclusion", "concepts")}
                  for item in search(db, a.query, a.field, a.limit)]
    elif a.op == "get":
        row = db.execute("SELECT payload FROM locator WHERE id=?", (a.id,)).fetchone()
        result = json.loads(row[0]) if row else None
    else:
        result = [json.loads(r[0]) for r in db.execute("SELECT stats FROM source ORDER BY key")]
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
