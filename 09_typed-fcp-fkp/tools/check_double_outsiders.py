#!/usr/bin/env python3
"""Random search for 'double outsiders' in branching finite grammars.

For a random acyclic CFG G (nonterminals 0..m-1, productions of A use only
B > A, right-hand sides with up to two nonterminals) with finite L = L(G,0):
  * X_A = L(G,A)^{RL} relative to L  (an exemplar SPP with kernel L(G,A));
  * Z_A = {x : c[x] in L for every derivation context c of A whose sibling
    nonterminals are filled with words of X}  (finite: siblings range over X,
    computed inside the factors of L);
  * Ck_A = the same contexts with siblings filled with kernel words only;
    Lemma S says Ck_A^<| = Z_A, checked here;
  * Z is a pre-fixed point unless some production has two children with
    outsiders that clash ('double outsiders'); the script counts such cases
    and prints a few.
Usage: python3 -I tools/check_double_outsiders.py [trials] [seed] [show]
"""
import itertools
import random
import sys


def factors(L):
    return {w[i:j] for w in L for i in range(len(w) + 1) for j in range(i, len(w) + 1)}


def closure_words(S, L, F):
    """S^{RL} relative to L, inside F."""
    ctx = None
    for x in S:
        cx = set()
        for w in L:
            k = w.find(x)
            while k != -1:
                cx.add((w[:k], w[k + len(x):]))
                k = w.find(x, k + 1)
        ctx = cx if ctx is None else ctx & cx
    return {y for y in F if all(p + y + q in L for p, q in ctx)}


def rand_grammar(rng, m):
    prods = []
    for A in range(m):
        for _ in range(rng.randint(1, 3)):
            rhs = []
            nts = 0
            for _ in range(rng.randint(1, 3)):
                if A < m - 1 and nts < 2 and rng.random() < 0.55:
                    rhs.append(rng.randint(A + 1, m - 1))
                    nts += 1
                else:
                    rhs.append(rng.choice('ab'))
            prods.append((A, tuple(rhs)))
    return prods


def yields(prods, m):
    Y = {}
    for A in reversed(range(m)):
        out = set()
        for B, rhs in prods:
            if B != A:
                continue
            part = {''}
            for s in rhs:
                part = {x + y for x in part for y in ({s} if isinstance(s, str) else Y[s])}
            out |= part
        Y[A] = out
    return Y


def contexts(prods, m, fill):
    C = {A: set() for A in range(m)}
    C[0].add(('', ''))
    for A in range(m):
        for B, rhs in prods:
            if B != A:
                continue
            for i, s in enumerate(rhs):
                if isinstance(s, str):
                    continue
                left = [({t} if isinstance(t, str) else fill[t]) for t in rhs[:i]]
                right = [({t} if isinstance(t, str) else fill[t]) for t in rhs[i + 1:]]
                for p, q in C[A]:
                    for ls in itertools.product(*left):
                        for rs in itertools.product(*right):
                            C[s].add((p + ''.join(ls), ''.join(rs) + q))
    return C


def run(rng):
    m = rng.randint(2, 5)
    prods = rand_grammar(rng, m)
    Y = yields(prods, m)
    L = Y[0]
    if not L or max(map(len, L)) > 14:
        return None
    reach = contexts(prods, m, Y)
    useful = [A for A in range(m) if Y[A] and reach[A]]
    prods = [(A, r) for A, r in prods if A in useful and all(isinstance(s, str) or s in useful for s in r)]
    F = factors(L)
    X = {A: closure_words(Y[A], L, F) for A in useful}
    fillX = {A: X[A] for A in useful}
    CZ = contexts(prods, m, fillX)
    CK = contexts(prods, m, {A: Y[A] for A in useful})
    Z = {A: {x for x in F if all(p + x + q in L for p, q in CZ[A])} for A in useful}
    ZK = {A: {x for x in F if all(p + x + q in L for p, q in CK[A])} for A in useful}
    lemmaS = all(Z[A] == ZK[A] for A in useful)
    clash = []
    for A, rhs in prods:
        part = {''}
        for s in rhs:
            part = {x + y for x in part for y in ({s} if isinstance(s, str) else Z[s])}
        bad = part - Z[A]
        if bad:
            clash.append((A, rhs, sorted(bad)[:3]))
    return lemmaS, clash, prods, L, X, Z


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    show = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    rng = random.Random(seed)
    n = s_fail = clashes = 0
    shown = 0
    for _ in range(trials):
        r = run(rng)
        if r is None:
            continue
        n += 1
        lemmaS, clash, prods, L, X, Z = r
        s_fail += not lemmaS
        if clash:
            clashes += 1
            if shown < show:
                shown += 1
                print('--- double outsiders')
                print(' prods:', prods)
                print(' L:', sorted(L, key=lambda w: (len(w), w)))
                for A in sorted(X):
                    out = sorted(Z[A] - X[A], key=lambda w: (len(w), w))
                    if out:
                        print(f'  Z_{A} minus X_{A}:', out[:6])
                print(' clash:', clash[:2])
    print(f'{n} grammars; Lemma S failures: {s_fail}; grammars with double outsiders: {clashes}')
    sys.exit(0 if s_fail == 0 else 1)


if __name__ == '__main__':
    main()
