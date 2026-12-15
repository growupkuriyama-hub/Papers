#!/usr/bin/env python3
"""Build source-pinned TeX cross-references; not logical proof dependencies."""
import argparse
import bisect
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kti import KINDS, record

REF = re.compile(r"(?<!\\)\\(?:ref|[Cc]ref|[Aa]utoref)\*?\s*\{([^{}]+)\}")
PROOF = re.compile(r"\s*\\begin\{proof\}(?:\s*\[[^\]\n]+\])?")
PROOF_TOKEN = re.compile(r"(?<!\\)\\(begin|end)\{proof\}")
MASKED = re.compile(r"(?<!\\)\\verb\*?(?P<delim>[^\w\s])[^\n]*?(?P=delim)"
                    r"|(?<!\\)\\begin\{(?P<env>verbatim\*?|lstlisting|minted)\}"
                    r".*?\\end\{(?P=env)\}", re.S)


def stripped(tex):
    """Blank common literal regions/comments without changing character offsets."""
    blank = lambda value: re.sub(r"[^\n]", " ", value)
    tex = MASKED.sub(lambda match: blank(match[0]), tex)
    def line(text):
        for m in re.finditer(r"%", text):
            i = m.start()
            count = i - len(text[:i].rstrip("\\"))
            if count % 2 == 0:
                return text[:i] + blank(text[i:])
        return text
    return "".join(map(line, tex.splitlines(keepends=True)))


def read_records(paths):
    rows, ids, versions = [], set(), {}
    for path in paths:
        for n, raw in enumerate(path.read_text().splitlines(), 1):
            if not raw.strip():
                continue
            try:
                row = json.loads(raw)
                if (not re.fullmatch(r"[0-9a-f]{40}", row["edition"])
                        or not re.fullmatch(r"[a-z0-9][a-z0-9.-]*", row["source"])):
                    raise ValueError("bad source key or Git revision")
                if versions.setdefault(row["source"], row["edition"]) != row["edition"]:
                    raise ValueError("multiple active revisions for one source")
                loc = row["locator"]
                for key in ("path", "end_path"):
                    val = loc[key]
                    pp = PurePosixPath(val)
                    if (not pp.parts or pp.is_absolute() or ".." in pp.parts or "\\" in val
                            or ":" in val or pp.suffix != ".tex"):
                        raise ValueError("not a repository-relative TeX path")
                if any(type(loc[key]) is not int or loc[key] < 1 for key in ("line", "end_line")):
                    raise ValueError("coordinates must be positive integers")
                if loc["path"] == loc["end_path"] and loc["end_line"] < loc["line"]:
                    raise ValueError("inverted source span")
                if row["kind"] not in KINDS.split():
                    raise ValueError("unsupported claim kind")
                ident = loc.get("label", f"{loc['path']}:{loc['line']}")
                if (not isinstance(ident, str) or not ident
                        or row["id"] != record(row["source"], row["edition"], row["kind"], loc, ident)["id"]
                        or row["id"] in ids):
                    raise ValueError("bad or duplicate record ID")
            except (TypeError, ValueError, KeyError, AttributeError) as exc:
                raise ValueError(f"{path}:{n}: invalid TeX record: {exc}") from exc
            ids.add(row["id"])
            rows.append(row)
    if not rows:
        raise ValueError("no records supplied")
    return rows


def spans(tex, loc, kind):
    offsets = [0] + [m.end() for m in re.finditer(r"\n", tex)]
    start_line, end_line = loc["line"], loc["end_line"]
    if end_line > len(offsets):
        raise ValueError("locator exceeds file")
    a = offsets[start_line-1]
    z = offsets[end_line] if end_line < len(offsets) else len(tex)
    start = re.search(r"\\begin\{" + kind + r"\*?\}", tex[a:z])
    if start is None or a + start.start() >= (offsets[start_line] if start_line < len(offsets) else z):
        raise ValueError("locator does not start at the expected environment")
    ends = list(re.finditer(r"\\end\{" + kind + r"\*?\}", tex[offsets[end_line-1]:z]))
    if len(ends) != 1:
        raise ValueError("locator does not end at one unambiguous environment")
    b = offsets[end_line-1] + ends[0].end()
    a += start.start()
    if loc.get("label") and not re.search(r"\\label\{" + re.escape(loc["label"]) + r"\}", tex[a:b]):
        raise ValueError("label does not occur in its recorded span")
    result = [("statement", a, b)]
    proof = PROOF.match(tex, b)
    if proof:
        depth = 1
        for m in PROOF_TOKEN.finditer(tex, proof.end()):
            depth += 1 if m[1] == "begin" else -1
            if depth == 0:
                result.append(("adjacent_proof", proof.end(), m.start()))
                break
    return offsets, result


def graph(rows, reader):
    index = {(r["source"], r["locator"]["label"]): r
             for r in rows if "label" in r["locator"]}
    counts = Counter()
    collected = {}
    for row in rows:
        loc = row["locator"]
        if loc["path"] != loc["end_path"]:
            counts["cross_file_skipped"] += 1
            continue
        tex = reader(row["edition"], loc["path"])
        try:
            offsets, sections = spans(tex, loc, row["kind"])
        except ValueError as exc:
            raise ValueError(f"{row['id']} {loc['path']}:{loc['line']}: {exc}") from exc
        counts["statement_spans"] += 1
        counts["adjacent_proof_spans"] += len(sections) - 1
        for section, a, b in sections:
            for m in REF.finditer(tex, a, b):
                for raw in m[1].split(","):
                    label = raw.strip()
                    target = index.get((row["source"], label))
                    if target is None:
                        counts["unindexed_reference_occurrences"] += 1
                        continue
                    if target["id"] == row["id"]:
                        counts["self_references_skipped"] += 1
                        continue
                    key = (row["id"], target["id"])
                    if key not in collected:
                        collected[key] = {"from": row["id"], "to": target["id"],
                                          "from_label": loc.get("label"), "to_label": label,
                                          "relation": "explicit_tex_reference",
                                          "source": row["source"], "edition": row["edition"],
                                          "evidence": []}
                    evidence = {"path": loc["path"], "line": bisect.bisect_right(offsets, m.start()),
                                "section": section}
                    if evidence not in collected[key]["evidence"]:
                        collected[key]["evidence"].append(evidence)
    return [v for _, v in sorted(collected.items())], dict(counts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="op", required=True)
    b = sub.add_parser("build")
    b.add_argument("repository", type=Path)
    b.add_argument("records", type=Path, nargs="+")
    n = sub.add_parser("neighbors")
    n.add_argument("graph", type=Path)
    n.add_argument("node", help="KTI ID or exact TeX label")
    n.add_argument("--source", help="disambiguate TeX labels between manuscripts")
    n.add_argument("--incoming", action="store_true")
    a = p.parse_args()
    if a.op == "build":
        @lru_cache(maxsize=64)
        def reader(revision, path):
            return stripped(subprocess.check_output(
                ["git", "-C", str(a.repository), "show", f"{revision}:{path}"]).decode())
        edges, stats = graph(read_records(a.records), reader)
        print(json.dumps(stats | {"edges": len(edges)}, sort_keys=True), file=sys.stderr)
    else:
        side = "to" if a.incoming else "from"
        edges = [e for e in map(json.loads, a.graph.read_text().splitlines())
                 if (not a.source or e["source"] == a.source)
                 and a.node in (e[side], e[f"{side}_label"])]
    for e in edges:
        print(json.dumps(e, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
