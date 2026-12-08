#!/usr/bin/env python3
"""Finite regression for the state tests and nonabelian prefix splices in §7."""
from collections import Counter
from itertools import permutations, product
from random import Random

S3 = tuple(permutations(range(3)))
ID = S3[0]
LET = ((1, 0, 2), (1, 2, 0))


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(3))


def prod(gs):
    g = ID
    for h in gs:
        g = mul(g, h)
    return g


def gamma(w):
    return prod(LET[int(c)] for c in w)


def words(k):
    return ("".join(w) for w in product("01", repeat=k))


def closure(sts, p, g0, g1):
    result = set(sts)
    for (mode, data), positive in sts:
        if mode == "P" and data == len(p):
            result.add((("I", ("", g0)), positive))
    for (mode, data), positive in tuple(result):
        if mode == "I" and data == ("", g1):
            result.add((("Q", 0), positive))
    return result


def runs(inp, entry, D, p, q, g0, g1, *, value=gamma):
    states = closure({(entry, False)}, p, g0, g1)
    for c in inp:
        nxt = set()
        for (mode, data), positive in states:
            if mode == "P" and data < len(p) and p[data] == c:
                nxt.add((("P", data + 1), positive))
            if mode == "Q" and data < len(q) and q[data] == c:
                nxt.add((("Q", data + 1), positive))
            if mode == "I":
                b, g = data
                b += c
                if len(b) == D:
                    nxt.add((("I", ("", mul(g, value(b)))), True))
                else:
                    nxt.add((("I", (b, g)), positive))
        states = closure(nxt, p, g0, g1)
    return {st for st, positive in states if positive}


def state_test(inp, entry, exit, D, p, q, g0, g1, *, ignore_buffer=False):
    i, v = entry
    j, w = exit
    if i == "Q" or j == "P":
        return False
    alpha, (b, g) = (p[v:], ("", g0)) if i == "P" else ("", v)
    beta, (bp, gp) = (q[:w], ("", g1)) if j == "Q" else ("", w)
    if not inp.startswith(alpha) or not inp.endswith(beta):
        return False
    u = inp[len(alpha):len(inp) - len(beta)]
    return ((len(b) + len(u) - len(bp)) % D == 0
            and (ignore_buffer or u.endswith(bp))
            and mul(g, mul(gamma(b), gamma(u))) == mul(gp, gamma(bp)))


def states(D, p, q, gs=S3):
    return ([("P", i) for i in range(len(p) + 1)]
            + [("I", (b, g)) for k in range(D) for b in words(k) for g in gs]
            + [("Q", i) for i in range(len(q) + 1)])


def main():
    rng = Random(62026)
    tested, accepted = Counter(), Counter()
    negative_buffer = False
    for D, p, q, g0, g1 in (
        (1, "", "", ID, S3[-1]), (2, "1", "0", S3[1], S3[-2]),
        (3, "01", "10", S3[-1], S3[1]),
    ):
        sts = states(D, p, q)
        inputs = list(words(4 * D + 1)) if D == 1 else [
            "".join(rng.choices("01", k=rng.randint(4 * D + 1, 4 * D + 8)))
            for _ in range(72)
        ]
        for inp in inputs:
            for entry in sts:
                actual = runs(inp, entry, D, p, q, g0, g1)
                for exit in sts:
                    pred = state_test(inp, entry, exit, D, p, q, g0, g1)
                    assert pred == (exit in actual), (D, inp, entry, exit)
                    modes = entry[0] + exit[0]
                    tested[modes] += 1
                    accepted[modes] += pred
                    if not pred and state_test(inp, entry, exit, D, p, q, g0, g1,
                                               ignore_buffer=True):
                        negative_buffer = True
    assert negative_buffer
    assert {k for k, c in accepted.items() if c} == {"PI", "PQ", "II", "IQ"}
    print(f"slice: {sum(tested.values())} long input/state-pair comparisons; "
          f"{sum(accepted.values())} positive; all nine mode pairs; buffer negative control detected")

    # Suffix splitter really keeps the larger original threshold; its literal
    # suffix can exceed the block length used by the splitter.
    def trivial(_word):
        return ID

    split_args = (("I", ("", ID)), 1, "", "101", ID, ID)
    assert ("Q", 3) in runs("0" * 17 + "101", *split_args, value=trivial)
    assert ("Q", 3) not in runs("0" * 17 + "100", *split_args, value=trivial)
    print("suffix splitter: literal suffix longer than the block length; positive and negative passed")

    for _ in range(8192):
        replacements = [tuple(rng.choices(S3, k=2)) for _ in range(len(S3))]
        gaps = rng.choices(S3, k=len(S3) + 1)
        old, new = [gaps[0]], [gaps[0]]
        for (a, b), gap in zip(replacements, gaps[1:]):
            old.append(prod((old[-1], a, gap)))
            new.append(prod((new[-1], b, gap)))
        ratios = [mul(q, inv(p)) for p, q in zip(old, new)]
        i, j = next((i, j) for j in range(1, len(ratios))
                    for i in range(j) if ratios[i] == ratios[j])
        spliced = [gaps[0]]
        for k, ((a, b), gap) in enumerate(zip(replacements, gaps[1:])):
            spliced.extend((b if i <= k < j else a, gap))
        assert prod(spliced) == old[-1]
    print("prefix splice: 8192 nonabelian cases passed")


if __name__ == "__main__":
    main()
