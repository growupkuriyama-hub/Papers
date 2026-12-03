"""Rec_o of TCS #1 (Sec. 4.1) with an arbitrary computable observer o, and a
bounded comparison of L(Rec_o(K)) with the target. EXPERIMENT ONLY.

Rec_o(K): nonterminal [x] for each nonempty factor x of K;
 (B) [xy] -> [x][y];  (U) [x] -> [y] if o(x)=o(y) and x,y share a context in K;
 (L) [a] -> a;        (S) S -> [w] for w in K.
We compute, for each nonterminal, its yields of length <= n by fixpoint
iteration, then compare S's yields with the target restricted to length <= n.
"""
import itertools, sys
from collections import defaultdict
from hier_lib import bic_of, in_dyck, in_ifthen

def rec_language(K, o, n):
    fac = set(); ctx = defaultdict(set)
    for w in K:
        for i in range(len(w)):
            for j in range(i + 1, len(w) + 1):
                fac.add(w[i:j]); ctx[w[i:j]].add((w[:i], w[j:]))
    fac = sorted(fac, key=lambda z: (len(z), z))
    unit = defaultdict(set)
    for x, y in itertools.permutations(fac, 2):
        if o(x) == o(y) and ctx[x] & ctx[y]:
            unit[x].add(y)
    Y = {x: set() for x in fac}
    changed = True
    while changed:
        changed = False
        for x in fac:
            new = set(Y[x])
            if len(x) == 1: new.add(x)
            for k in range(1, len(x)):
                l, r = x[:k], x[k:]
                for u in Y[l]:
                    for v in Y[r]:
                        if len(u) + len(v) <= n: new.add(u + v)
            for y in unit[x]: new |= Y[y]
            if new != Y[x]:
                Y[x] = new; changed = True
    out = set()
    for w in K: out |= Y[w]
    return out

def target_words(member, alphabet, n):
    return {"".join(t) for m in range(1, n + 1) for t in itertools.product(alphabet, repeat=m) if member("".join(t))}

def run(name, K, o, member, alphabet, n):
    got = rec_language(K, o, n); want = target_words(member, alphabet, n)
    over = sorted(got - want, key=len)[:3]; under = sorted(want - got, key=len)[:3]
    print(f"{name}: |K|={len(K)}, length<={n}: target {len(want)}, hypothesis {len(got)}, "
          f"overgen {len(got-want)} {over}, undergen {len(want-got)} {under}")
    sys.stdout.flush()

if __name__ == "__main__":
    ALLOWED = {"aa", "ap", "pc", "ca", "cp"}
    def g(w):  # finite local typing: first, last, all bigrams allowed
        return (w[0], w[-1], all(w[k:k+2] in ALLOWED for k in range(len(w) - 1)))
    h1 = lambda w: bic_of(w, "a", "b")
    h2 = lambda w: bic_of(w, "([", ")]")
    hif = lambda w: (bic_of(w, "a", "c"), g(w))
    triv = lambda w: 0
    # D_1 with height observer, and the same sample with trivial / finite observers
    K1 = ["ab", "aabb", "abab"]
    run("D1, height", K1, h1, in_dyck, "ab", 10)
    run("D1, trivial (Clark-Eyraud)", K1, triv, in_dyck, "ab", 10)
    run("D1, length mod 2", K1, lambda w: len(w) % 2, in_dyck, "ab", 10)
    # D_2 with UNTYPED height observer
    K2 = ["()", "[]", "(())", "([])", "[()]", "()[]", "[][]"]
    run("D2, untyped height", K2, h2, in_dyck, "()[]", 8)
    # if-then with height(a,c) x local typing
    Kif = ["p", "apcp", "aapcpcp", "apcapcp"]
    run("if-then, height x local", Kif, hif, in_ifthen, "acp", 13)
    run("if-then, local only (finite)", Kif, lambda w: g(w), in_ifthen, "acp", 13)
