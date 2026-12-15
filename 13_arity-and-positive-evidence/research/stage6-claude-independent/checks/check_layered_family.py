"""Finite check of the layered family L_{k,lam} (Goal B lower bound / Goal A without F_s).
# usage: python3 check_layered_family.py 2,2,g 2,4,g 3,2,g 3,3,x 4,2,g 2,8,g   (k,lam,g=check grammar too)
Sigma = {a, b1, ..., b_{k-1}} (letters encoded as 0..k-1, 0='a').
Y_1 = {b1} u {a^lam};  Y_j = {b_j} u Y_{j-1}^lam;  L = Y_{k-1}^lam   (k>=2)
s(letter j) = j in the chain semilattice ({0..k-1}, max).
Checks: (1) grammar language = L, (2) characterisation by weights/alignment,
(3) substitutability w.r.t. s (same type + shared context => same distribution),
(4) rho(a) = infinity, (5) shortest representative of (start, type 0) = lam^k."""
import itertools, sys
from collections import defaultdict

def build_L(k, lam):
    Y = {(1,), (0,)*lam}
    for j in range(2, k):
        Y = {(j,)} | {sum(t, ()) for t in itertools.product(sorted(Y), repeat=lam)}
    return {sum(t, ()) for t in itertools.product(sorted(Y), repeat=lam)}

def grammar_L(k, lam):
    # E_t doubling to a^lam, Z_j -> b_j | W^{(j-1)}_s, W^{(j)}_t doubling of Z_j; lam = 2^s
    s = lam.bit_length() - 1; assert 1 << s == lam
    E = {(0,)}
    for _ in range(s): E = {x + y for x in E for y in E}
    W = E
    for j in range(1, k):
        Z = {(j,)} | W
        W = Z
        for _ in range(s): W = {x + y for x in W for y in W}
    return W

def weight(w, lam): return sum(lam ** c for c in w)

def char_ok(w, k, lam):
    if weight(w, lam) != lam ** k: return False
    pos = 0
    for c in w:
        if c >= 1 and pos % (lam ** c) != 0: return False
        pos += lam ** c
    return True

def check(k, lam, use_grammar):
    L = grammar_L(k, lam) if use_grammar else build_L(k, lam)
    if use_grammar: assert L == build_L(k, lam), "grammar != L"
    # characterisation on all words up to max length? only on L-members and small perturbations
    for w in L: assert char_ok(w, k, lam)
    D = defaultdict(set)
    for w in L:
        n = len(w)
        for i in range(n):
            for j in range(i + 1, n + 1):
                D[w[i:j]].add((w[:i], w[j:]))
    typ = lambda u: max(u)
    ctx_index = defaultdict(list)
    for u, ds in D.items():
        for c in ds: ctx_index[(typ(u), c)].append(u)
    bad = 0
    for (t, c), us in ctx_index.items():
        f = frozenset(D[us[0]])
        for u in us[1:]:
            if frozenset(D[u]) != f: bad += 1
    a = (0,)
    rho_inf = all(D[a] != D.get((0,) * (1 + d), set()) for d in range(1, lam ** k + 1))
    reps = [u for u in D if typ(u) == 0 and ((), ()) in D[u]]
    return len(L), len(D), bad, rho_inf, min(map(len, reps)) if reps else None

for k, lam, g in [(int(a),int(b),c=="g") for a,b,c in [x.split(",") for x in sys.argv[1:]]]:
    nL, nF, bad, rho_inf, rep = check(k, lam, g)
    print(f"k={k} lam={lam} grammar={g}: |L|={nL} factors={nF} violations={bad} rho=inf:{rho_inf} shortest_rep_type0={rep} (lam^k={lam**k})")
