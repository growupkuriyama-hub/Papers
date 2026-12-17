"""Finite regression for Proposition 6.2 (rank-zero evidence under sharing).

Random RTGs (C=1) over a fixed ranked alphabet and random observers.
Builds the typed refinement, the stage-selected yields, the reaching
contexts of Theorem 3.5, and checks that every observation has at most
2*C*n_h distinct subtrees. A regression check, not a proof.
"""
import itertools, random, sys

ARITY = {"a": 0, "b": 0, "g": 1, "f": 2}

def run(seed):
    rnd = random.Random(seed)
    q = rnd.choice([2, 3])
    table = {s: {args: rnd.randrange(q) for args in itertools.product(range(q), repeat=k)}
             for s, k in ARITY.items()}
    nN = rnd.randint(2, 6)
    rules = set()
    for _ in range(rnd.randint(nN, 3 * nN)):
        s = rnd.choice(list(ARITY))
        rules.add((rnd.randrange(nN), s, tuple(rnd.randrange(nN) for _ in range(ARITY[s]))))
    rules = sorted(rules)
    # typed refinement with productivity stages
    stage, typed_rules = {}, []
    changed, st = True, 0
    while changed:
        changed, st = False, st + 1
        new = {}
        for X, s, ch in rules:
            for ps in itertools.product(range(q), repeat=len(ch)):
                kids = list(zip(ch, ps))
                if all(k in stage for k in kids):
                    x = (X, table[s][ps])
                    if x not in stage and x not in new:
                        new[x] = (s, tuple(kids))
        for x, r in new.items():
            stage[x] = (st, r)
            changed = True
    if not stage:
        return None
    for X, s, ch in rules:
        for ps in itertools.product(range(q), repeat=len(ch)):
            kids = tuple(zip(ch, ps))
            if all(k in stage for k in kids):
                typed_rules.append(((X, table[s][ps]), s, kids))
    # chosen yields as hash-consed terms
    yields = {}
    for x in sorted(stage, key=lambda x: stage[x][0]):
        s, kids = stage[x][1]
        yields[x] = (s,) + tuple(yields[k] for k in kids)
    # reaching contexts from initial pairs (nonterminal 0 initial)
    init = [x for x in stage if x[0] == 0]
    if not init:
        return None
    reach = {x: ("HOLE",) for x in init}
    frontier = list(init)
    while frontier:
        nxt = []
        for x in frontier:
            for (lhs, s, kids) in typed_rules:
                if lhs != x:
                    continue
                for i, k in enumerate(kids):
                    if k in reach:
                        continue
                    ctx = (s,) + tuple("HOLE" if j == i else yields[kk] for j, kk in enumerate(kids))
                    reach[k] = plug(reach[x], ctx)
                    nxt.append(k)
        frontier = nxt
    reach_pairs = [x for x in stage if x in reach]
    nh = len(reach_pairs)
    obs = [plug(reach[x], yields[x]) for x in reach_pairs]
    for (lhs, s, kids) in typed_rules:
        if lhs in reach and all(k in reach for k in kids):
            obs.append(plug(reach[lhs], (s,) + tuple(yields[k] for k in kids)))
    worst = max(len(subtrees(t)) for t in obs)
    assert worst <= 2 * 1 * nh, (seed, worst, nh)
    return worst, nh

def plug(ctx, t):
    if ctx == ("HOLE",) or ctx == "HOLE":
        return t
    return (ctx[0],) + tuple(plug(c, t) if contains_hole(c) else c for c in ctx[1:])

def contains_hole(c):
    if c == "HOLE" or c == ("HOLE",):
        return True
    return isinstance(c, tuple) and any(contains_hole(x) for x in c[1:])

def subtrees(t, acc=None):
    acc = set() if acc is None else acc
    if t not in acc:
        acc.add(t)
        for c in t[1:]:
            subtrees(c, acc)
    return acc

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    done = ratio = 0
    for seed in range(n):
        r = run(seed)
        if r:
            done += 1
            ratio = max(ratio, r[0] / (2 * r[1]))
    print(f"PASS: {done} nonempty random RTG/observer instances; "
          f"max (distinct subtrees per observation)/(2 n_h) = {ratio:.3f}")
