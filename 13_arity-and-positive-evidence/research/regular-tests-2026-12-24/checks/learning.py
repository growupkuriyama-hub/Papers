"""Finite tests of Section 7. Only the standard library is needed.

Use finite languages of all permutations of one word, with the trivial
typing. In any shared context the tuple's total letter counts are forced,
so all required arities hold. The toy code preserves these languages but
is deliberately neither idempotent nor multiplicative. This isolates the
rule test from the particular reduction algorithm tested in multi.py.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Enable assertions.")


def plain(w):
    return w


def code(w):
    u = "".join(sorted(w))
    return u[::-1] if u == w else u


def subsets(items):
    for i in range(len(items)+1):
        for s in combinations(sorted(items), i):
            yield frozenset(s)


def apply(op, args):
    if op == "concat":
        return ("".join(x for x, in args),)
    if op == "pair":
        return (args[0][0], args[1][0])
    if op == "cross":
        (a, b), (c, d) = args
        return (a+c+b+d,)
    if op == "unit":
        return args[0]
    assert op in ("a", "b") and not args
    return (op,)


def fill(E, x):
    return "".join(a+b for a, b in zip(E, x))+E[-1]


@lru_cache(None)
def candidates(l, c, cap):
    # Letter, concatenation, pairing, interleaving and identity operations.
    # Left names and arguments are in H. The output need not be in H.
    H = [w for n in range(1, l+1) for w in map("".join, product("ab", repeat=n))
         if c == plain or w == "".join(sorted(w)) or w == "".join(sorted(w, reverse=True))]
    one = [(w,) for w in H]
    two = [(u, v) for u, v in product(H, repeat=2) if len(u)+len(v) < l]
    by_size = defaultdict(list)
    for x in one+two:
        by_size[len(x), sum(map(len, x))].append(x)
    ops = [("a", ()), ("b", ())]
    ops.extend(("unit", (x,)) for x in one+two)
    ops.extend(("pair", args) for args in product(one, repeat=2))
    ops.extend(("cross", args) for args in product(two, repeat=2))
    for k in range(2, min(cap or l, l)+1):
        ops.extend(("concat", args) for args in product(one, repeat=k)
                   if sum(len(t[0]) for t in args) <= l)
    tests = set()
    for op, args in ops:
        z = apply(op, args)
        d, n = len(z), sum(map(len, z))
        if n+d-1 > l:
            continue
        # All positive data in these fixtures have length l.
        for x in by_size[d, n]:
            short = [w for w in H if len(w) <= l-n]
            ends = [""]+short
            for E in product(ends, *([short]*(d-1)), ends):
                if sum(map(len, E)) != l-n:
                    continue
                tests.add((c(fill(E, x)), c(fill(E, z)), x, op, args, z))
    return one, tests


def reconstruct(K, c, cap):
    l = max(map(len, K), default=0)
    if not l:
        return K, 0, 0, 0
    names, tests = candidates(l, c, cap)
    starts = [x for x in names if c(x[0]) in K]
    rules = {(x, op, args, z) for u, v, x, op, args, z in tests if u in K and v in K}
    table = defaultdict(set)
    changed = True
    while changed:
        changed = False
        for x, op, args, z in rules:
            for a in product(*(table[y] for y in args)):
                t = apply(op, a)
                assert sorted("".join(x)) == sorted("".join(t))
                if t not in table[x]:
                    table[x].add(t)
                    changed = True
    generated = {w for x in starts for w, in table[x]}
    return (K | generated, sum(op == "cross" for _, op, _, _ in rules),
            sum(len(args) > 2 for _, _, args, _ in rules),
            sum(any(u not in {x[0] for x in names} for u in z) for _, _, _, z in rules))


def witness(L, c):
    # One binary spelling per sentence, using a right comb.
    F = set()
    def visit(u, w, v):
        name = c(w)
        F.add(c(c(u)+name+c(v)))
        rhs = w if len(w) == 1 else visit(u, w[:1], w[1:]+v)+visit(u+w[:1], w[1:], v)
        F.add(c(c(u)+rhs+c(v)))
        return name
    for w in L:
        if w:
            visit("", w, "")
        else:
            F.add(w)
    return frozenset(F)


def run():
    assert code(code("ab")) != code("ab") and code("a")+code("b") != code("ab")
    cases = exact = crosses = high = outside = locks = 0
    for n in range(1, 5):
        for i in range(n+1):
            words = frozenset(map("".join, permutations("a"*i+"b"*(n-i))))
            for c, cap in ((plain, 2), (code, 2), (code, None)):
                results = {}
                for K in subsets(words):
                    out, x, h, y = reconstruct(K, c, cap)
                    assert K <= out <= words
                    results[K] = out
                    cases += 1
                    crosses += x
                    high += h
                    outside += y
                for eps in (frozenset(), frozenset({""})):
                    L = words | eps
                    F = witness(L, c)
                    assert F <= L and len(F) <= len({c(w) for w in L})
                    for K in subsets(L):
                        out = results[K-{""}] | (K & eps)
                        if F <= K:
                            assert out == L
                            exact += 1
                        assert all(out <= results[(K | {w})-{""}] | ((K | {w}) & eps)
                                   for w in L-K)
                    seen, hypothesis, repeated = set(), set(), False
                    prefix = sorted(F)+[min(F, key=len)]
                    for w in prefix+sorted(L):
                        first = w in seen and not repeated
                        seen.add(w)
                        if first or w not in hypothesis:
                            hypothesis = results[frozenset(seen)-{""}] | (seen & eps)
                        repeated |= first
                        if repeated:
                            assert hypothesis == L
                    locks += 1
    for K in (frozenset(), frozenset({""})):
        assert reconstruct(K, code, None)[0] == K
    assert crosses and high and outside
    print("Finite reconstructions and characteristic supersets", cases, exact)
    print("Crossing rules, ranks above two, outputs outside the name pool", crosses, high, outside)
    print("Locking prefixes followed by full positive lists", locks)


if __name__ == "__main__":
    run()
