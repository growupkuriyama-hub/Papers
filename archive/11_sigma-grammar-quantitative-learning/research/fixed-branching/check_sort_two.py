"""Check the two-hole obstruction in the n=1 native witnesses."""
from itertools import product

leaf = ()
def f(l, r): return (l, r)

P = [leaf]
for _ in range(10):
    P.append(f(P[-1], P[-1]))

def check(op, value, anchor, side, tags):
    # Phase labels 0, 2, 4, 6 for the successive u and b phases.
    def step(t, tag, d):
        return f(t, tag) if d == 0 else f(tag, t)

    def word(w, t=anchor):
        for j in reversed(w):
            t = step(t, tags[j], side if j != "8" else 1-side)
        return t

    def Z1(x, y): return word("02", step(y, x, side))
    def Z2(x, y): return step(word("20", y), x, side)

    def val(t):
        return (t if isinstance(t, int) else value if t == leaf
                else op(*(val(c) for c in t)))

    assert all(val(Z1(x,y)) == val(Z2(x,y)) for x,y in product(range(2), repeat=2))
    def apply(prefix, Z, tag, suffix):
        return word(prefix, Z(tags[tag], word(suffix)))

    accept = {word(w) for w in ["46020246", "8028"]}
    assert apply("46", Z1, "0", "246") == apply("46", Z2, "0", "246") in accept
    assert apply("4602", Z1, "4", "6") in accept
    assert apply("4602", Z2, "4", "6") == word("46024206") not in accept
    # For NAND/NOR, arbitrary tag variants have the same set of phase words.
    # Check rejection against all 2^8 + 2^4 concrete mirror choices, not
    # just against the one chosen variant above.
    if all(len(t) and t[0] != t[1] for t in tags.values()):
        rejected = apply("4602", Z2, "4", "6")
        for w in ["46020246", "8028"]:
            for bits in product(range(2), repeat=len(w)):
                t = anchor
                for j, m in reversed(list(zip(w, bits))):
                    tag = tags[j] if not m else tags[j][::-1]
                    t = step(t, tag, side if j != "8" else 1-side)
                assert t != rejected

def variants(op, value, anchor, side, tags):
    check(op, value, anchor, side, tags)
    check(lambda x,y: op(y,x), value, anchor, 1-side, tags)

variants(lambda x,y: 1-x, 0, P[10], 0, dict(zip("02468",[P[j] for j in (0,2,4,6,8)])))
variants(lambda x,y: (1-x)|y, 0, f(P[8],leaf), 1, dict(zip("02468",[P[j] for j in (5,3,6,2,4)])))
for value,H,js in [(0,9,(0,2,4,6,1)), (1,8,(1,5,3,7,0))]:
    tags = dict(zip("02468",[f(P[H],P[j]) for j in js]))
    check(lambda x,y: 1-(x&y), value, P[H+1], 1, tags)
    check(lambda x,y: 1-(x|y), 1-value, P[H+1], 1, tags)
print("PASS: projection, implication, NAND, NOR, their stated leaf labels and mirrors")
