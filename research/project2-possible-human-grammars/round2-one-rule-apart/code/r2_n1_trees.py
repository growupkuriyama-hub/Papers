#!/usr/bin/env python3
"""R2-N1: selection spine Sigma_m (V_i selects N_i and V_{i+1}P), model fixed in 06 Part I.

Implementation 1 (gen): generate all derivable strings by DP over token subsets, INDEXED atoms X_i, N_i.
Implementation 2 (cky): for every permutation of the 2m tokens, CKY parse with UNINDEXED atoms X, N and
                        check the semantic dependencies {(V_i,N_i)} U {(V_i,V_{i+1})} and root V_1.
Rule sets: ALL, CORE (= ALL minus backward crossed composition, degree 1-2, mixed counts as crossed), HARM.
Usage: python3 r2_n1_trees.py MMAX_GEN MMAX_CKY
"""
import itertools, sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_a1_cost import formula_cost

def lexicon(m, indexed=True):
    """token ids: V_i -> ('V',i), N_i -> ('N',i). categories: (head, args) args outermost-first,
    each arg (slash, atom, owner). head owner stored separately as (head_atom, head_owner)."""
    X = (lambda i: 'X%d' % i) if indexed else (lambda i: 'X')
    N = (lambda i: 'N%d' % i) if indexed else (lambda i: 'N')
    lex = {}
    for i in range(1, m+1):
        V = ('V', i); cats = []
        for a in '/\\':
            if i < m:
                for b in '/\\':
                    cats.append(((X(i), V), ((b, X(i+1), V), (a, N(i), V))))   # complement first
                    cats.append(((X(i), V), ((a, N(i), V), (b, X(i+1), V))))   # NP first
            else:
                cats.append(((X(i), V), ((a, N(i), V),)))
        lex[V] = cats
        lex[('N', i)] = [((N(i), ('N', i)), ())]
    return lex

def combine(L, R, rules):
    """L, R: categories ((atom, owner), args). Returns list of (cat, dep, rule) for L placed left of R."""
    out = []
    (lh, largs), (rh, rargs) = L, R
    # forward: L is functor with first arg '/Y'
    if largs and largs[0][0] == '/':
        _, Y, own = largs[0]
        if rh[0] == Y:
            if not rargs:
                if '>' in rules: out.append(((lh, largs[1:]), (own, rh[1]), '>'))
            elif len(rargs) <= 2:
                harm = all(s == '/' for s, _, _ in rargs)
                r = '>B' if harm else '>Bx'
                if r in rules: out.append(((lh, rargs + largs[1:]), (own, rh[1]), r))
    # backward: R is functor with first arg '\Y'
    if rargs and rargs[0][0] == '\\':
        _, Y, own = rargs[0]
        if lh[0] == Y:
            if not largs:
                if '<' in rules: out.append(((rh, rargs[1:]), (own, lh[1]), '<'))
            elif len(largs) <= 2:
                harm = all(s == '\\' for s, _, _ in largs)
                r = '<B' if harm else '<Bx'
                if r in rules: out.append(((rh, largs + rargs[1:]), (own, lh[1]), r))
    return out

RULESETS = {
    'ALL':  {'>', '<', '>B', '<B', '>Bx', '<Bx'},
    'CORE': {'>', '<', '>B', '<B', '>Bx'},
    'HARM': {'>', '<', '>B', '<B'},
}

def gen(m, rules, lex=None):
    """Implementation 1: all strings (tuples of tokens) derivable to X_1 (indexed atoms)."""
    if lex is None: lex = lexicon(m, True)
    toks = [('V', i) for i in range(1, m+1)] + [('N', i) for i in range(1, m+1)]
    T = len(toks)
    chart = collections.defaultdict(lambda: collections.defaultdict(set))   # mask -> cat -> set(strings)
    for t, tok in enumerate(toks):
        for c in lex[tok]: chart[1 << t][c].add((tok,))
    for size in range(2, T+1):
        for mask in range(1, 1 << T):
            if bin(mask).count('1') != size: continue
            sub = (mask - 1) & mask
            while sub:
                A, B = sub, mask ^ sub
                if A in chart and B in chart:
                    for ca, sa in chart[A].items():
                        for cb, sb in chart[B].items():
                            for c, dep, r in combine(ca, cb, rules):
                                tgt = chart[mask][c]
                                for x in sa:
                                    for y in sb: tgt.add(x + y)
                sub = (sub - 1) & mask
    full = (1 << T) - 1
    res = set()
    for c, ss in chart[full].items():
        if c[0][0] == 'X1' and not c[1]: res |= ss
    return res

def cky_accepts(s, m, rules, lex):
    """Implementation 2: CKY on string s (tuple of tokens) with unindexed atoms; semantic check."""
    n = len(s)
    target = frozenset([(('V', i), ('N', i)) for i in range(1, m+1)] + [(('V', i), ('V', i+1)) for i in range(1, m)])
    cell = {}
    for i, tok in enumerate(s):
        cell[(i, i+1)] = {(c, frozenset()) for c in lex[tok]}
    for length in range(2, n+1):
        for i in range(0, n-length+1):
            j = i+length; acc = set()
            for k in range(i+1, j):
                for (c1, d1) in cell[(i, k)]:
                    for (c2, d2) in cell[(k, j)]:
                        for c, dep, r in combine(c1, c2, rules):
                            dd = d1 | d2 | {dep}
                            if dd <= target: acc.add((c, dd))
            cell[(i, j)] = acc
    return any(c[0] == ('X', ('V', 1)) and not c[1] and d == target for c, d in cell[(0, n)])

def proj_V(s): return tuple(t[1] for t in s if t[0] == 'V')

def av213(p):
    n = len(p)
    return not any(p[j] < p[i] and any(p[k] > p[i] for k in range(j+1, n)) for i in range(n) for j in range(i+1, n))

def main(MG=4, MC=4):
    out = {}
    for m in range(1, MG+1):
        for name, R in RULESETS.items():
            L = gen(m, R)
            P = {proj_V(s) for s in L}
            cross = tuple([('N', i) for i in range(1, m+1)] + [('V', i) for i in range(1, m+1)])
            nested = tuple([('N', i) for i in range(1, m+1)] + [('V', i) for i in range(m, 0, -1)])
            seps = {p for p in itertools.permutations(range(1, m+1)) if formula_cost(p) is not None}
            a213 = {p for p in itertools.permutations(range(1, m+1)) if av213(p)}
            info = dict(n_orders=len(L), n_verb_projections=len(P),
                        cross_serial_in=cross in L, nested_in=nested in L,
                        proj_subset_Av213=P <= a213, proj_eq_Av213=P == a213,
                        proj_subset_Sep=P <= seps, proj_eq_Sep=P == seps,
                        proj_outside_Sep=sorted(''.join(map(str, p)) for p in P - seps),
                        proj_outside_Av213=sorted(''.join(map(str, p)) for p in P - a213))
            out[f'gen_m{m}_{name}'] = info
            print(f'[gen] m={m} {name}:', info, flush=True)
            if m <= MC:
                lexu = lexicon(m, False)
                Lc = set()
                toks = [('V', i) for i in range(1, m+1)] + [('N', i) for i in range(1, m+1)]
                for s in itertools.permutations(toks):
                    if cky_accepts(s, m, R, lexu): Lc.add(s)
                out[f'cky_m{m}_{name}'] = dict(n_orders=len(Lc), equal_to_gen=(Lc == L),
                                              gen_minus_cky=len(L - Lc), cky_minus_gen=len(Lc - L))
                print(f'[cky] m={m} {name}:', out[f'cky_m{m}_{name}'], flush=True)
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'r2_n1_trees.json'), 'w'), indent=1)

if __name__ == '__main__':
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    b = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    main(a, b)
