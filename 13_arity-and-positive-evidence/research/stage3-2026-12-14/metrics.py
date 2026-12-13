"""Structural metrics of a LaTeX manuscript (standard library only).

Usage: python3 -I metrics.py MAIN.tex [MAIN2.tex ...]
Expands \\input, drops the bibliography and counts, separately for the
main text and the appendices: words, formal claims, proofs, proof words,
cross references and the depth of the claim dependency graph.
"""
import re
import sys
from pathlib import Path
from statistics import median

ENVS = ("theorem", "lemma", "proposition", "corollary")


def expand(main):
    path = Path(main).resolve().parent
    text = Path(main).read_text()
    return re.sub(r"\\input\{([^}]+)\}",
                  lambda m: (path / (m[1] + ".tex")).read_text(), text)


def strip(s):
    s = re.sub(r"(?<!\\)%.*", "", s)
    s = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", "", s, flags=re.S)
    s = re.sub(r"\\section\*\{Declaration.*?(?=\\section|\\appendix|\\end\{document\})", "", s, flags=re.S)
    return s


def claims(s):
    """Labelled claims with the text of their statement and following proof."""
    pat = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")\}(\[[^\]]*\])?(.*?)\\end\{\1\}"
                     r"(\s*(?:[^\\]|\\(?!begin\{(?:" + "|".join(ENVS) + r")\}))*?\\begin\{proof\}(.*?)\\end\{proof\})?",
                     re.S)
    out = {}
    for m in pat.finditer(s):
        lab = re.search(r"\\label\{([^}]+)\}", m[3])
        if lab:
            body = m[3] + (m[5] or "")
            out[lab[1]] = (m[1], body)
    return out


def depth(graph):
    memo = {}

    def d(v, stack=()):
        if v in memo:
            return memo[v]
        if v in stack:
            return 0
        memo[v] = 1 + max((d(u, stack + (v,)) for u in graph.get(v, ()) if u in graph), default=0)
        return memo[v]
    return max((d(v) for v in graph), default=0)


def part(s, name):
    proofs = re.findall(r"\\begin\{proof\}(?:\[[^\]]*\])?(.*?)\\end\{proof\}", s, re.S)
    pw = sorted(len(p.split()) for p in proofs)
    envs = {e: len(re.findall(r"\\begin\{" + e + r"\}", s)) for e in ENVS}
    cl = claims(s)
    graph = {k: set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", b)) - {k} for k, (_, b) in cl.items()}
    edges = sum(len(v & set(cl)) for v in graph.values())
    print(f"  [{name}] words {len(s.split())}  claims {sum(envs.values())} {envs}")
    print(f"     proofs {len(pw)}  proof words {sum(pw)}  median {median(pw) if pw else 0}"
          f"  max5 {pw[-5:]}  >400w {sum(x > 400 for x in pw)}")
    refs = len(re.findall(r"\\(?:eq)?ref\{", s))
    paras = len(re.findall(r"\\paragraph\{", s))
    emph = len(re.findall(r"\\emph\{", s))
    # Prose outside formal statements, proofs and examples, after the introduction.
    rest = re.split(r"\\section\{", s, maxsplit=2)
    rest = rest[2] if len(rest) > 2 else s
    loose = re.sub(r"\\begin\{(" + "|".join(ENVS + ("proof", "example")) + r")\}.*?\\end\{\1\}", "", rest, flags=re.S)
    print(f"     prose outside claims/proofs/examples after the first section {len(loose.split())}")
    print(f"     refs {refs}  claim-to-claim edges {edges}  dependency depth {depth(graph)}"
          f"  paragraphs {paras}  emph {emph}")


for main in sys.argv[1:]:
    s = strip(expand(main))
    body, _, app = s.partition("\\appendix")
    print(main)
    part(body, "main text")
    if app:
        part(app, "appendices")
    part(s, "total")
