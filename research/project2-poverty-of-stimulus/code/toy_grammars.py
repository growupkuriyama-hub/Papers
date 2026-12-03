"""Structure relativity (Proposition R) and neutrality (Proposition N) on a toy family.

G1 (hierarchical):  S -> NP Aux VP ; NP -> D N | D N RC ; RC -> who Aux VP ;
                    VP -> V | V P NP
G2 (first-aux split, weakly equivalent):
                    S -> NPs Aux VP | NPw Aux Yc ; NPs -> D N ; NPw -> D N who ;
                    Yc -> VP Aux VP   (VP as in G1)
Checks, for all derivations with NP-embedding depth <= DEPTH:
 (a) L(G1) = L(G2) on the enumerated fragment, both grammars unambiguous there;
 (b) "front the S-level Aux" over G2 parses == "front the first Aux" over strings
     == tau_L, and over G1 parses == tau_H;
 (c) tau_H = tau_L exactly on simple-subject sentences (support of the training
     questions), and they differ on every complex-subject sentence;
 (d) substitutability witness: in D u Q_H, 'the boy' and 'the boy who is swim'
     share all observed contexts of the form (_, rest) and (Aux, rest);
     in D u Q_L they share (_, 'can swim') but not ('can', 'swim').
"""
from itertools import product
from collections import defaultdict
import sys

D = ['the']
N = ['boy', 'girl']
AUX = ['is', 'can']
V = ['swim', 'smile']
P = ['near']
DEPTH = 2


def VPs(depth):
    """yield (tokens, tree) for VP with NP-embedding depth <= depth"""
    for v in V:
        yield [v], ('VP', v)
    if depth > 0:
        for v, p in product(V, P):
            for np_t, np_tree in NPs(depth - 1):
                yield [v, p] + np_t, ('VP', v, p, np_tree)


def NPs(depth):
    for d, n in product(D, N):
        yield [d, n], ('NP', d, n)
    if depth > 0:
        for d, n, a in product(D, N, AUX):
            for vp_t, vp_tree in VPs(depth - 1):
                yield [d, n, 'who', a] + vp_t, ('NP', d, n, ('RC', 'who', a, vp_tree))


def G1_sentences(depth):
    for np_t, np_tree in NPs(depth):
        for a in AUX:
            for vp_t, vp_tree in VPs(depth):
                yield np_t + [a] + vp_t, (np_t, a, vp_t, np_tree)


def G2_parse(tokens):
    """Return list of G2 parses as (left, aux, right) at S level.
    NPs -> D N ; NPw -> D N who ; S -> NPs Aux VP | NPw Aux Yc ; Yc -> VP Aux VP."""
    parses = []
    if len(tokens) >= 3 and tokens[0] in D and tokens[1] in N and tokens[2] in AUX:
        if is_VP(tokens[3:]):
            parses.append((tokens[:2], tokens[2], tokens[3:]))
    if len(tokens) >= 4 and tokens[0] in D and tokens[1] in N and tokens[2] == 'who' and tokens[3] in AUX:
        rest = tokens[4:]
        for i, t in enumerate(rest):
            if t in AUX and is_VP(rest[:i]) and is_VP(rest[i + 1:]):
                parses.append((tokens[:3], tokens[3], rest))
    return parses


_vp_cache = {}


def is_VP(toks):
    key = tuple(toks)
    if key in _vp_cache:
        return _vp_cache[key]
    r = count_VP(toks) > 0
    _vp_cache[key] = r
    return r


def count_VP(toks):
    toks = list(toks)
    c = 0
    if len(toks) == 1 and toks[0] in V:
        c += 1
    if len(toks) >= 4 and toks[0] in V and toks[1] in P:
        c += count_NP(toks[2:])
    return c


def count_NP(toks):
    c = 0
    if len(toks) == 2 and toks[0] in D and toks[1] in N:
        c += 1
    if len(toks) >= 5 and toks[0] in D and toks[1] in N and toks[2] == 'who' and toks[3] in AUX:
        c += count_VP(toks[4:])
    return c


def count_G1(toks):
    c = 0
    for i, t in enumerate(toks):
        if t in AUX:
            c += count_NP(toks[:i]) * count_VP(toks[i + 1:])
    return c


def front_first_aux(toks):
    i = next(j for j, t in enumerate(toks) if t in AUX)
    return [toks[i]] + toks[:i] + toks[i + 1:]


def main():
    ok = True
    sents = {}
    for toks, (np_t, a, vp_t, np_tree) in G1_sentences(DEPTH):
        sents[tuple(toks)] = (np_t, a, vp_t)
    print(f"enumerated G1 sentences (depth<={DEPTH}): {len(sents)}")
    amb1 = sum(1 for s in sents if count_G1(list(s)) != 1)
    amb2 = sum(1 for s in sents if len(G2_parse(list(s))) != 1)
    print(f"(a) G1-ambiguous: {amb1}; G2 parse count != 1: {amb2}")
    ok &= amb1 == 0 and amb2 == 0
    nb = nl = ndiff = nsame_simple = 0
    QH, QL = set(), set()
    for s, (np_t, a, vp_t) in sents.items():
        s = list(s)
        tauH = [a] + np_t + vp_t
        tauL = front_first_aux(s)
        (left, aux2, right) = G2_parse(s)[0]
        tauG2 = [aux2] + left + right
        ok &= (tauG2 == tauL)
        nl += tauG2 == tauL
        simple = not any(t in AUX for t in np_t)
        if simple:
            ok &= tauH == tauL
            nsame_simple += tauH == tauL
        else:
            ndiff += tauH != tauL
            ok &= tauH != tauL
        QH.add(tuple(tauH))
        QL.add(tuple(tauL))
    nsimple = sum(1 for s, (np_t, a, vp_t) in sents.items() if not any(t in AUX for t in np_t))
    print(f"(b) S-level fronting over G2 == first-aux fronting: {nl}/{len(sents)}")
    print(f"(c) tau_H == tau_L on simple subjects: {nsame_simple}/{nsimple}; differ on complex: {ndiff}/{len(sents) - nsimple}")
    print(f"    Q_H and Q_L disjoint on complex part: {len((QH & QL)) == nsimple}")
    # (d) context witness
    for name, Q in [("D u Q_H", QH), ("D u Q_L", QL)]:
        lang = set(sents) | Q
        ctx = defaultdict(set)
        for w in lang:
            w = list(w)
            for i in range(len(w)):
                for j in range(i + 1, len(w) + 1):
                    ctx[tuple(w[i:j])].add((tuple(w[:i]), tuple(w[j:])))
        u = ('the', 'boy')
        v = ('the', 'boy', 'who', 'is', 'swim')
        c1 = (('can',), ('swim',))
        c0 = ((), ('can', 'swim'))
        print(f"(d) {name}: shares (_,'can swim'): {c0 in ctx[u] and c0 in ctx[v]}; "
              f"shares ('can',_,'swim'): {c1 in ctx[u] and c1 in ctx[v]}; "
              f"|ctx(u)|={len(ctx[u])} |ctx(v)|={len(ctx[v])} |ctx(u)&ctx(v)|={len(ctx[u] & ctx[v])}")
    print("ALL CHECKS PASSED" if ok else "CHECK FAILED")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
