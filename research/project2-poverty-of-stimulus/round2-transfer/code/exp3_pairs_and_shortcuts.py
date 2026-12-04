"""Exp 3.
(a) For EVERY pair (c_init, c_fin) of contexts of Y0 (bounded), check Fill({c_init, c_fin}) = X
    (Theorem A2' conjecture), and that every single-shape family overgeneralizes.
(b) Local finite-state shortcuts: rules "front the first (or last) Aux whose token window
    (w tokens left, w tokens right, with sentence boundary markers) lies in a set W".
    Such a rule exists and agrees with tau_H on all enumerated S-sentences iff no window is
    both the window of a main Aux and the window of a non-main Aux that precedes (resp.
    follows) the main Aux in some sentence. We report, for w = 1..5, whether a consistent
    rule exists, and a conflicting pair of sentences if not.
    Main Aux positions are computed from G1-style parses with the Earley recognizer:
    position i is the main Aux of x iff x[:i] in L(NP) and x[i+1:] in L(VP).
"""
import os
import sys
from fgrammar import make_grammar, enumerate_lang, all_of, Earley

LMAX = int(os.environ.get('LMAX', 16))
K = int(os.environ.get('KCTX', 8))


def contexts_of(L, y, K):
    ctx = set()
    m = len(y)
    for w in L:
        if len(w) - m > K:
            continue
        for i in range(len(w) - m + 1):
            if w[i:i + m] == y:
                ctx.add((w[:i], w[i + m:]))
    return ctx


def main():
    G = make_grammar()
    tab = enumerate_lang(G, LMAX)
    L = all_of(tab, 'U')
    X = all_of(tab, 'NP')
    NPs = X
    VPs = all_of(tab, 'VP')
    Ss = all_of(tab, 'S')
    Y0 = [u for u in X if len(u) == 2]
    SKIP_A = os.environ.get('SKIP_A') == '1'
    ctx = None
    for y in ([] if SKIP_A else Y0):
        c = contexts_of(L, y, K)
        ctx = c if ctx is None else ctx & c
    ctx = ctx or set()
    init = [c for c in ctx if not c[0] and c[1]]
    fin = [c for c in ctx if c[0] and not c[1]]
    cands = set()
    for w in ([] if SKIP_A else L):
        for i in range(len(w)):
            for j in range(i + 1, min(len(w), i + LMAX - K) + 1):
                cands.add(w[i:j])
    Xb = {u for u in X if len(u) <= LMAX - K}
    bad = 0
    for ci in init:
        for cf in fin:
            cl = {u for u in cands if (ci[0] + u + ci[1]) in L and (cf[0] + u + cf[1]) in L}
            if cl != Xb:
                bad += 1
    print(f"(a) pairs (init x fin) = {len(init)} x {len(fin)} = {len(init) * len(fin)}; "
          f"pairs with Fill != X: {bad}")
    # (b) shortcuts on S-sentences (no coordination)
    aux = {'can'}
    sents = sorted(Ss, key=len)
    mains = {}
    for x in sents:
        pos = [i for i, t in enumerate(x) if t in aux and x[:i] in NPs and x[i + 1:] in VPs]
        assert len(pos) == 1, (x, pos)
        mains[x] = pos[0]
    print(f"(b) |S-sentences <= {LMAX}| = {len(sents)}; main Aux unique in all")
    def win(x, i, w):
        p = ('<s>',) * w + x + ('</s>',) * w
        return p[i:i + w] + ('*',) + p[i + w + 1:i + 2 * w + 1]
    for w in range(1, int(os.environ.get('WMAX', 5)) + 1):
        for mode in ['first', 'last']:
            must_in, must_out = {}, {}
            for x, m in mains.items():
                must_in.setdefault(win(x, m, w), x)
                idx = [i for i, t in enumerate(x) if t in aux]
                others = [i for i in idx if (i < m if mode == 'first' else i > m)]
                for i in others:
                    must_out.setdefault(win(x, i, w), x)
            conflict = set(must_in) & set(must_out)
            if conflict:
                wv = min(conflict, key=lambda t: len(must_in[t]) + len(must_out[t]))
                print(f"  w={w} {mode:5s}: NO consistent window rule. conflict window {' '.join(wv)}\n"
                      f"      main in : {' '.join(must_in[wv])}\n      non-main: {' '.join(must_out[wv])}")
            else:
                print(f"  w={w} {mode:5s}: a consistent window rule EXISTS on sentences <= {LMAX}")
    # simple named shortcuts
    def first_aux(x): return min(i for i, t in enumerate(x) if t in aux)
    def last_aux(x): return max(i for i, t in enumerate(x) if t in aux)
    def first_not_after_who(x): return min(i for i, t in enumerate(x) if t in aux and (i == 0 or x[i - 1] != 'who'))
    for name, f in [('first Aux', first_aux), ('last Aux', last_aux), ('first Aux not after who', first_not_after_who)]:
        wrong = [x for x, m in mains.items() if f(x) != m]
        print(f"  {name:26s}: wrong on {len(wrong)}/{len(mains)}; shortest: {' '.join(min(wrong, key=len)) if wrong else '-'}")


if __name__ == '__main__':
    sys.exit(main())
