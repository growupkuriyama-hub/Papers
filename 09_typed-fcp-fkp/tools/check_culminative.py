#!/usr/bin/env python3
"""Finite check of the culminative family X_n (exactly one mark).

Encoding: a -> 'a', floor brackets -> '[' ']', ceiling brackets -> '{' '}'.
X_n = words of L_n with exactly one '{' (obligatory and culminative mark).
For n = 2..N (default 7) it checks, relative to X_n (built directly; compared
with its definition inside L_n for n <= 4):
  * |X_n| = 2^n - 1 and min{|w| : w in X_n} = 3*2^(n-1) (attained by {w*_{n-1}});
  * the grammar J_n with nonterminals (E_i,0) (0<=i<n), (E_i,1) (1<=i<=n),
      (E_0,0) -> a,  (E_i,0) -> [ (E_{i-1},0) (E_{i-1},0) ],
      (E_i,1) -> { (E_{i-1},0) } | [ (E_{i-1},1) (E_{i-1},0) ] | [ (E_{i-1},0) (E_{i-1},1) ],
    initial (E_n,1), generates X_n, has 2n nonterminals, 4n-2 productions, rho = 4;
  * strong 1-FKP: {w*_i}^{RL} = {w*_i} and {{w*_{i-1}}}^{RL} = X_i (height-i trees
    with exactly one mark), so kappa = 3*2^(n-1) equals the lower bound;
  * strong 1-FCP with one context per nonterminal; the shortest admissible
    context of each nonterminal is computed, giving ell;
  * rho + ell >= 3*2^(n-1) for J_n (the general lower bound);
  * total lengths of both presentations.
For n = 2..R (default 4) it also checks context rigidity relative to L_n:
  if (p,q) is the context of an E_i-node of a word of L_n, then
  {y : pyq in L_n} = L(G_n, E_i).
Usage: python3 -I tools/check_culminative.py [N] [R]
"""
import sys


def levels(n):
    E = [{'a'}]
    for _ in range(n):
        prev = E[-1]
        E.append({'[' + x + y + ']' for x in prev for y in prev}
                 | {'{' + x + '}' for x in prev})
    return E


def wstar(i):
    w = 'a'
    for _ in range(i):
        w = '[' + w + w + ']'
    return w


def one_mark_levels(n):
    """X[i] = height-i trees with exactly one mark (i >= 1)."""
    X = [set()]
    for i in range(1, n + 1):
        w = wstar(i - 1)
        X.append({'{' + w + '}'}
                 | {'[' + x + w + ']' for x in X[i - 1]}
                 | {'[' + w + x + ']' for x in X[i - 1]})
    return X


def contexts(lang, x):
    out = set()
    for m in lang:
        k = m.find(x)
        while k != -1:
            out.add((m[:k], m[k + len(x):]))
            k = m.find(x, k + 1)
    return out


def fits(lang, p, q):
    return {m[len(p):len(m) - len(q)] for m in lang
            if len(m) >= len(p) + len(q) and m.startswith(p) and m.endswith(q)}


def closure(lang, kernel):
    ctx = set.intersection(*(contexts(lang, x) for x in kernel))
    result = None
    for p, q in ctx:
        f = fits(lang, p, q)
        result = f if result is None else result & f
    return result


def node_contexts(m):
    """Contexts (p,q, height) of all nodes of the unique tree of m in L_n."""
    out = []

    def parse(k):
        # returns (end, height) of the term starting at k
        c = m[k]
        if c == 'a':
            out.append((k, k + 1, 0))
            return k + 1, 0
        if c == '{':
            e, h = parse(k + 1)
            assert m[e] == '}'
            out.append((k, e + 1, h + 1))
            return e + 1, h + 1
        assert c == '['
        e1, h1 = parse(k + 1)
        e2, h2 = parse(e1)
        assert m[e2] == ']' and h1 == h2
        out.append((k, e2 + 1, h1 + 1))
        return e2 + 1, h1 + 1

    end, _ = parse(0)
    assert end == len(m)
    return [(m[:s], m[e:], h) for s, e, h in out]


def check(n):
    X = one_mark_levels(n)
    Xn = X[n]
    ok = True
    if n <= 4:  # compare with the definition inside L_n
        ok &= Xn == {m for m in levels(n)[n] if m.count('{') == 1}
    ok &= len(Xn) == 2 ** n - 1
    minlen = min(map(len, Xn))
    ok &= minlen == 3 * 2 ** (n - 1)
    ok &= '{' + wstar(n - 1) + '}' in Xn
    # yields of J_n
    Y = {(i, 0): {wstar(i)} for i in range(n)}
    Y.update({(i, 1): X[i] for i in range(1, n + 1)})
    prods = [((0, 0), ['a'])]
    for i in range(1, n):
        prods.append(((i, 0), ['[', (i - 1, 0), (i - 1, 0), ']']))
    for i in range(1, n + 1):
        prods.append(((i, 1), ['{', (i - 1, 0), '}']))
        if i >= 2:
            prods.append(((i, 1), ['[', (i - 1, 1), (i - 1, 0), ']']))
            prods.append(((i, 1), ['[', (i - 1, 0), (i - 1, 1), ']']))
    ok &= len(Y) == 2 * n and len(prods) == 4 * n - 2
    rho = max(len(r) for _, r in prods)
    ok &= rho == 4

    def expand(rhs, fam):
        out = {''}
        for s in rhs:
            part = {s} if isinstance(s, str) else fam[s]
            out = {x + y for x in out for y in part}
        return out

    # least fixed point equals Y (strong property needs exact yields)
    for A in Y:
        gen = set().union(*(expand(r, Y) for B, r in prods if B == A))
        ok &= gen == Y[A]
    ok &= Y[(n, 1)] == Xn
    # strong 1-FKP
    K = {(i, 0): wstar(i) for i in range(n)}
    K.update({(i, 1): '{' + wstar(i - 1) + '}' for i in range(1, n + 1)})
    for A, k in K.items():
        ok &= closure(Xn, {k}) == Y[A]
    kappa = max(map(len, K.values()))
    ok &= kappa == 3 * 2 ** (n - 1) == minlen
    # strong 1-FCP: shortest single context naming each nonterminal
    best = {}
    for A in Y:
        cands = set.intersection(*(contexts(Xn, y) for y in Y[A]))
        good = [(p, q) for p, q in cands if fits(Xn, p, q) == Y[A]]
        ok &= bool(good)
        best[A] = min(good, key=lambda c: len(c[0]) + len(c[1]))
    ell = max(len(p) + len(q) for p, q in best.values())
    ok &= rho + ell >= 3 * 2 ** (n - 1)
    tot_rules = sum(len(r) + 1 for _, r in prods)
    tot_fkp = tot_rules + sum(len(k) + 1 for k in K.values())
    tot_fcp = tot_rules + sum(len(p) + len(q) + 1 for p, q in best.values())
    return ok, dict(n=n, words=len(Xn), minlen=minlen, N=2 * n,
                    prods=len(prods), rho=rho, kappa=kappa, ell=ell,
                    tot_fkp=tot_fkp, tot_fcp=tot_fcp,
                    ell_by_A={A: len(p) + len(q) for A, (p, q) in best.items()})


def check_rigidity(n):
    E = levels(n)
    Ln = E[n]
    ok = True
    seen = set()
    for m in Ln:
        for p, q, h in node_contexts(m):
            if (p, q) in seen:
                continue
            seen.add((p, q))
            ok &= fits(Ln, p, q) == E[h]
    return ok, len(seen)


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    allok = True
    for n in range(2, N + 1):
        ok, d = check(n)
        allok &= ok
        print(f"n={n}: {'ok' if ok else 'FAIL'}  |X_n|={d['words']} min|w|={d['minlen']} "
              f"|N|={d['N']} prods={d['prods']} rho={d['rho']} kappa={d['kappa']} "
              f"ell={d['ell']} total(FKP)={d['tot_fkp']} total(FCP)={d['tot_fcp']}")
    for n in range(2, R + 1):
        ok, c = check_rigidity(n)
        allok &= ok
        print(f"rigidity n={n}: {'ok' if ok else 'FAIL'} ({c} node contexts)")
    print('ALL OK' if allok else 'SOME CHECK FAILED')
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
