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
import xml.etree.ElementTree as ET
from pathlib import Path, PurePosixPath

VERSION = 2
KINDS = "theorem lemma proposition corollary definition fact claim property observation counterexample algorithm conjecture problem remark example"
TEX = re.compile(r"\\begin\{(" + "|".join(KINDS.split()) + r")\*?\}(?:\s*\[([^\]\n]{1,200})\])?|\\end\{(" + "|".join(KINDS.split()) + r")\*?\}|\\label\{([^{}\n]+)\}|\\(?:input|include)\{([^{}\n]+)\}")
PDF_EXTRACTOR = "poppler-bbox-v3"
KIND_PATTERN = "|".join(KINDS.split())
PDF_KIND = re.compile(r"(?:" + KIND_PATTERN + r")", re.I)
# Standalone alphabetic labels require a heading delimiter; "Theorem A
# implies ..." is frequently an ordinary citation. Numbered citations
# are still possible and remain candidates, not verified headings.
PDF = re.compile(r"^\s*(" + KIND_PATTERN + r")\s+"
                 r"(\d+(?:[.\-–]\d+)*(?=[.):\s]|$)|"
                 r"(?-i:[A-Z])(?:\.\d+)+(?=[.):\s]|$)|"
                 r"(?-i:[A-Z])(?=\s*[.:(]))", re.I)
SCHEMA = """
CREATE TABLE IF NOT EXISTS policy(visibility TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS source(key TEXT PRIMARY KEY, revision TEXT, checksum TEXT, stats TEXT);
CREATE TABLE IF NOT EXISTS locator(id TEXT PRIMARY KEY, source_key TEXT NOT NULL, payload TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS formula(key TEXT NOT NULL, id TEXT NOT NULL,
    source_key TEXT NOT NULL, PRIMARY KEY(key, id));
CREATE INDEX IF NOT EXISTS formula_source ON formula(source_key);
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
    try:
        version = db.execute("PRAGMA user_version").fetchone()[0]
        if version not in (0, 1, VERSION):
            raise ValueError(f"unsupported database version {version}; rebuild from sources")
        if version == 0:
            db.executescript(SCHEMA)
        mode = "private" if private else "public"
        with db:
            # Serialize concurrent openings and migrate only after checking
            # visibility. The locator JSON is the authoritative stored data.
            db.execute("BEGIN IMMEDIATE")
            prev = db.execute("SELECT visibility FROM policy LIMIT 1").fetchone()
            if prev and prev[0] != mode:
                raise ValueError("database policy differs; use a separate database")
            if not prev:
                db.execute("INSERT INTO policy VALUES (?)", (mode,))
            version = db.execute("PRAGMA user_version").fetchone()[0]
            if version == 1:
                db.execute("DELETE FROM search")
                for key, payload in db.execute("SELECT source_key,payload FROM locator"):
                    insert_search(db, key, json.loads(payload))
            db.execute(f"PRAGMA user_version={VERSION}")
        return db
    except BaseException:
        db.close()
        raise


def search_text(value):
    """Preserve scalar text; join legacy lists of text without splitting words."""
    if isinstance(value, str):
        return value
    if isinstance(value, list):
        return " ".join(value)
    if value is None:
        return ""
    raise ValueError("search field must be text or a list of text")


def insert_search(db, key, item):
    fields = ("heading", "statement", "assumptions", "conclusion", "concepts")
    db.execute("INSERT INTO search VALUES (?,?,?,?,?,?,?)",
               (item["id"], key, *(search_text(item.get(name)) for name in fields)))


def cached(db, key, rev, checksum):
    row = db.execute("SELECT stats FROM source WHERE key=? AND revision=? AND checksum=?",
                     (key, rev, checksum)).fetchone()
    return json.loads(row[0]) | {"unchanged": True} if row else None


def update(db, key, rev, checksum, items, **stats):
    stats = {"source": key, "records": len(items), **stats}
    with db:
        for table in ("search", "locator", "formula"):
            db.execute(f"DELETE FROM {table} WHERE source_key=?", (key,))
        for item in items:
            db.execute("INSERT INTO locator VALUES (?,?,?)",
                       (item["id"], key, json.dumps(item, ensure_ascii=False)))
            for alias in {formula_key(surface) for surface in item.get("formulas", [])} - {""}:
                db.execute("INSERT INTO formula VALUES (?,?,?)", (alias, item["id"], key))
            insert_search(db, key, item)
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


def pdf_locations(data, locator_path, checksum):
    """Find candidate headings in Poppler's block-local lines; retain no prose."""
    # Some PDFs make Poppler emit raw glyph/control codes forbidden in XML 1.0.
    # Replacement (not deletion) avoids accidentally joining neighboring tokens.
    xml, sanitized = re.subn(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff]", "\ufffd",
                             data.decode("utf-8"))
    root = ET.fromstring(xml)
    items, empty = [], []
    pages = root.findall(".//{*}page")
    for page_no, page in enumerate(pages, 1):
        if not page.findall(".//{*}word"):
            empty.append(page_no)
        line_no = 0
        for block in page.findall(".//{*}block"):
            lines = block.findall("{*}line")
            values = [" ".join(w.text or "" for w in line.findall("{*}word")).strip()
                      for line in lines]
            for j, (line, value) in enumerate(zip(lines, values)):
                line_no += 1
                m = PDF.match(value)
                span = 1
                if not m and PDF_KIND.fullmatch(value) and j + 1 < len(lines):
                    # Never cross columns/blocks or match a far-away following line.
                    top = float(line.attrib["yMin"])
                    bottom = float(line.attrib["yMax"])
                    following = lines[j + 1].attrib
                    if (0 < float(following["yMin"]) - top <= 2.2 * (bottom - top)
                            and abs(float(following["xMin"]) - float(line.attrib["xMin"]))
                            <= 2 * (bottom - top)):
                        m = PDF.match(value + " " + values[j + 1])
                        span = 2
                if m:
                    first = line.attrib
                    last = lines[j + span - 1].attrib
                    kind, number = m.groups()
                    box = [min(float(first["xMin"]), float(last["xMin"])),
                           float(first["yMin"]),
                           max(float(first["xMax"]), float(last["xMax"])),
                           float(last["yMax"])]
                    loc = dict(path=locator_path, pdf_page=page_no, text_line=line_no,
                               line_span=span, printed_label=number, sha256=checksum,
                               bbox=box, extractor=PDF_EXTRACTOR)
                    identity = f"{PDF_EXTRACTOR}:{page_no}:{line_no}:{kind.lower()}:{number}"
                    items.append((kind.lower(), loc, identity, f"{kind} {number}"))
    return items, len(pages), empty, sanitized


def pdf_index(db, file, key, expected, locator_path):
    if db.execute("SELECT visibility FROM policy").fetchone() != ("private",):
        raise ValueError("PDF ingestion requires a private database")
    # Feed the very bytes whose hash was checked rather than reopening the file.
    data = file.read_bytes()
    checksum = digest(data)
    if checksum != expected.lower():
        raise ValueError(f"{key}: PDF SHA-256 mismatch")
    old = cached(db, key, checksum, checksum)
    if (old is not None and old.get("extractor") == PDF_EXTRACTOR
            and old.get("locator_path") == locator_path):
        return old
    xml = subprocess.run(["pdftotext", "-bbox-layout", "-", "-"], input=data,
                         check=True, capture_output=True).stdout
    found, pages, empty, sanitized = pdf_locations(xml, locator_path, checksum)
    if pages == 0:
        raise ValueError("Poppler returned no pages")
    items = [record(key, checksum, kind, loc, identity, heading)
             for kind, loc, identity, heading in found]
    return update(db, key, checksum, checksum, items, pages=pages, no_text_pages=empty,
                  private=True, raw_text_saved=False, extractor=PDF_EXTRACTOR,
                  locator_path=locator_path, xml_replaced_controls=sanitized)


def catalog_index(db, root, catalog, ids=None, limit=None):
    import yaml
    entries = yaml.safe_load(catalog.read_text())["papers"]
    if ids:
        missing = set(ids) - {e["id"] for e in entries}
        if missing:
            raise ValueError(f"unknown catalog IDs: {', '.join(sorted(missing))}")
        entries = [e for e in entries if e["id"] in ids]
    if limit is not None:
        if limit < 1:
            raise ValueError("catalog limit must be positive")
        entries = entries[:limit]
    for e in entries:
        try:
            yield pdf_index(db, checked_path(root, e["pdf_path"]), e["id"], e["sha256"], e["pdf_path"])
        except (OSError, ValueError, ET.ParseError, subprocess.CalledProcessError) as exc:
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


SUPERSCRIPTS = dict(zip("⁰¹²³⁴⁵⁶⁷⁸⁹ⁿᵗ", "0123456789nt"))
FORMULA_SYMBOLS = {"Σ": r"\Sigma", "τ": r"\tau", "η": r"\eta",
                   "≤": r"\le", "≥": r"\ge", "Ω": r"\Omega", "·": r"\cdot",
                   "∼": r"\sim", "→": r"\to", "−": "-"}
FORMULA_ESCAPES = {r"\left": "", r"\right": "", r"\leq": r"\le",
                   r"\geq": r"\ge", r"\neq": r"\ne", r"\rightarrow": r"\to"}


def formula_key(text):
    """Conservative spelling normalization, not a TeX parser or an algebra CAS."""
    text = unicodedata.normalize("NFC", text.strip())
    for left, right in ((r"\(", r"\)"), (r"\[", r"\]"), ("$$", "$$"), ("$", "$")):
        if text.startswith(left) and text.endswith(right) and len(text) >= len(left + right):
            text = text[len(left):-len(right)]
            break
    text = re.sub(r"[⁰¹²³⁴⁵⁶⁷⁸⁹ⁿᵗ]+", lambda m: "^{" +
                  "".join(SUPERSCRIPTS[c] for c in m[0]) + "}", text)
    # Tokenize control words before discarding layout spaces. For example
    # \Omega x is two tokens but \Omegax is one unknown command.
    parts = []
    for token in re.findall(r"\\[A-Za-z]+|\\[^\s]|[^\s]", text):
        token = FORMULA_ESCAPES.get(token, FORMULA_SYMBOLS.get(token, token))
        if token:
            parts.append(token)
    i = 0
    result = []
    while i < len(parts):
        if (i + 3 < len(parts) and parts[i] in ("^", "_")
                and parts[i+1] == "{" and parts[i+3] == "}"
                and parts[i+2] not in "{}"):
            result.extend([parts[i], parts[i+2]])
            i += 4
        else:
            result.append(parts[i])
            i += 1
    return " ".join(result)


def search_formula(db, query, source=None, limit=10):
    key = formula_key(query)
    if not key:
        return []
    rows = db.execute("""SELECT l.payload FROM formula f JOIN locator l ON f.id=l.id
        WHERE f.key=? AND (? IS NULL OR f.source_key=?) ORDER BY f.source_key, f.id LIMIT ?""",
        (key, source, source, max(1, min(50, limit)))).fetchall()
    return [json.loads(r[0]) for r in rows]


def search(db, query, field=None, limit=10, *, match="all", source=None):
    terms = re.findall(r"[^\W_]+", unicodedata.normalize("NFKC", query), re.UNICODE)
    if not terms:
        return []
    if field not in (None, "heading", "statement", "assumptions", "conclusion", "concepts"):
        raise ValueError("unknown search field")
    if match not in ("all", "any"):
        raise ValueError("unknown match mode")
    sep = " AND " if match == "all" else " OR "
    expr = sep.join(f'"{t}"' for t in dict.fromkeys(terms[:30]))
    if field:
        expr = f"{field}: ({expr})"
    rows = db.execute("""SELECT l.payload FROM search JOIN locator l ON search.id=l.id
        WHERE search MATCH ? AND (? IS NULL OR l.source_key=?)
        ORDER BY bm25(search,0,0,6,3,3,3,2), search.id LIMIT ?""",
        (expr, source, source, max(1, min(50, limit)))).fetchall()
    return [json.loads(r[0]) for r in rows]


def japanese_bigrams(text):
    """Adjacent Japanese-script characters; no morphological analysis."""
    runs = re.findall(r"[\u3041-\u30ff\u3400-\u4dbf\u4e00-\u9fff\u3005]+",
                      unicodedata.normalize("NFKC", text))
    return {run[i:i+2] for run in runs for i in range(len(run)-1)}


def search_japanese(db, query, source, field=None, limit=10):
    """Opt-in edition-scoped character-overlap retrieval."""
    if not source:
        raise ValueError("Japanese search requires an explicit source edition")
    fields = ("heading", "statement", "assumptions", "conclusion", "concepts")
    if field is not None and field not in fields:
        raise ValueError("unknown search field")
    needles = japanese_bigrams(query)
    if not needles:
        return []
    matches = []
    for raw, in db.execute("SELECT payload FROM locator WHERE source_key=?", (source,)):
        row = json.loads(raw)
        terms = set()
        for name in (fields if field is None else (field,)):
            value = row.get(name)
            if isinstance(value, list):
                value = " ".join(x for x in value if isinstance(x, str))
            if isinstance(value, str):
                terms.update(japanese_bigrams(value))
        overlap = needles & terms
        if len(overlap) >= min(2, len(needles)):
            matches.append((len(overlap), len(terms), row["id"], row))
    matches.sort(key=lambda item: (-item[0], item[1], item[2]))
    return [row for _, _, _, row in matches[:max(1, min(50, limit))]]


def locate(db, source, key):
    """Exact edition-scoped TeX label or printed identifier, with no ranking."""
    rows = db.execute(
        """SELECT payload FROM locator WHERE source_key=? AND
           (json_extract(payload, '$.locator.label')=? OR
            json_extract(payload, '$.locator.printed_label')=? OR
            json_extract(payload, '$.lean.statement_number')=?)
           ORDER BY id""", (source, key, key, key))
    return [json.loads(row[0]) for row in rows]


def pdf_counts(db):
    """Report current private PDF coverage, without source identifiers."""
    if db.execute("SELECT visibility FROM policy").fetchone() != ("private",):
        raise ValueError("PDF counts require a private database")
    keys, hashes, records, pages, textless, outdated = 0, set(), 0, 0, 0, 0
    for checksum, raw in db.execute("SELECT checksum, stats FROM source"):
        stats = json.loads(raw)
        if stats.get("private") is not True or "extractor" not in stats:
            continue
        keys += 1
        hashes.add(checksum)
        records += stats["records"]
        pages += stats["pages"]
        textless += len(stats["no_text_pages"])
        outdated += stats["extractor"] != PDF_EXTRACTOR
    return dict(indexed_pdf_source_keys=keys, distinct_pdf_hashes=len(hashes),
                extra_alias_keys=keys-len(hashes), locator_rows=records,
                page_observations=pages, textless_page_observations=textless,
                source_keys_with_noncurrent_extractor=outdated)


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
    b.add_argument("--id", action="append", help="restrict to a catalog ID (repeatable)")
    b.add_argument("--limit", type=int, help="cap selected entries in catalog order")
    c = sub.add_parser("curated")
    c.add_argument("file")
    s = sub.add_parser("search")
    s.add_argument("query")
    s.add_argument("--field", choices=["heading", "statement", "assumptions", "conclusion", "concepts"])
    s.add_argument("--limit", type=int, default=10)
    s.add_argument("--source")
    options = s.add_mutually_exclusive_group()
    options.add_argument("--any", action="store_true", help="match any query token")
    options.add_argument("--ja", action="store_true", help="Japanese bigram lookup; requires --source")
    options.add_argument("--formula", action="store_true", help="lookup a curated formula spelling")
    l = sub.add_parser("locate", help="find an exact label or printed number in one source")
    l.add_argument("key")
    l.add_argument("--source", required=True)
    g = sub.add_parser("get")
    g.add_argument("id")
    sub.add_parser("stats")
    sub.add_parser("pdf-counts", help="aggregate current private PDF coverage")
    a = p.parse_args()
    if a.op in ("pdf", "catalog") and not a.private:
        p.error("PDF ingestion requires --private and a separate local database")
    if a.op == "pdf-counts" and not a.private:
        p.error("pdf-counts requires --private")
    if a.op == "search" and a.formula and a.field:
        p.error("--formula cannot be combined with --field")
    db = connect(a.db, a.private)
    if a.op == "tex":
        result = tex_index(db, Path(a.root).resolve(), a.main, a.source, a.edition)
    elif a.op == "pdf":
        result = pdf_index(db, Path(a.file), a.source, a.sha256, a.locator)
    elif a.op == "catalog":
        result = list(catalog_index(db, Path(a.root).resolve(), Path(a.catalog), a.id, a.limit))
    elif a.op == "curated":
        result = list(curated_index(db, Path(a.file)))
    elif a.op == "search":
        if a.ja and not a.source:
            p.error("--ja requires --source")
        matches = (search_japanese(db, a.query, a.source, a.field, a.limit) if a.ja else
                   search_formula(db, a.query, a.source, a.limit) if a.formula else
                   search(db, a.query, a.field, a.limit,
                          match="any" if a.any else "all", source=a.source))
        result = [{k: v for k, v in item.items() if k not in
                   ("statement", "assumptions", "conclusion", "concepts")}
                  for item in matches]
    elif a.op == "locate":
        result = locate(db, a.source, a.key)
    elif a.op == "pdf-counts":
        result = pdf_counts(db)
    elif a.op == "get":
        row = db.execute("SELECT payload FROM locator WHERE id=?", (a.id,)).fetchone()
        result = json.loads(row[0]) if row else None
    else:
        result = [json.loads(r[0]) for r in db.execute("SELECT stats FROM source ORDER BY key")]
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
