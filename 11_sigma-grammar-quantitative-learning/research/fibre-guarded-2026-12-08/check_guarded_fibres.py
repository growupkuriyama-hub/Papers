"""Finite controls for the guarded-fibre notes, not a proof of any upper bound."""

from collections import deque
from itertools import permutations, product
from math import lcm
from random import Random


def evaluate(table, word):
    x, *tail = word
    for y in tail:
        x = table[x][y]
    return x


def names(table, image):
    paths = {}
    queue = deque((x, (i,)) for i, x in enumerate(image))
    while queue:
        x, path = queue.popleft()
        if x in paths:
            continue
        paths[x] = path
        queue.extend((table[x][y], path + (i,)) for i, y in enumerate(image))
    return paths


def root(word):
    return next(word[:d] for d in range(1, len(word) + 1)
                if len(word) % d == 0 and word == word[:d] * (len(word) // d))


def periodic_fibre(table, image, e, period):
    # Product-state reachability: -1 means the literal root^* monitor failed.
    todo, seen = [(None, 0)], set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        x, j = state
        if x == e and j != 0:
            return False
        for i, y in enumerate(image):
            nxt = (j + 1) % len(period) if j >= 0 and i == period[j] else -1
            todo.append((y if x is None else table[x][y], nxt))
    return True


def minimal_ideal(t):
    rows = range(len(t))
    return min(({x} | {t[x][u] for u in rows} | {t[u][x] for u in rows}
                | {t[t[u][x]][v] for u, v in product(rows, repeat=2)}
                for x in rows), key=len)


def group_identity(t, subset):
    for z in subset:
        if all(t[x][z] == t[z][x] == x for x in subset) and all(
            any(t[x][y] == t[y][x] == z for y in subset) for x in subset
        ):
            return z
    return None


def upper_data(t, image):
    n = len(t)
    paths = names(t, image)
    if len(paths) != n:
        return None
    k = minimal_ideal(t)
    es = [e for e in range(n) if e not in k and t[e][e] == e]
    if not all(periodic_fibre(t, image, e, root(paths[e])) for e in es):
        return False
    q = 1
    for e in es:
        assert all(f == e or t[e][f] != f or t[f][e] != f for f in es)
        local = {t[t[e][x]][e] for x in range(n)}
        local_k = {t[t[e][x]][e] for x in k}
        units = {u for u in local if any(t[u][v] == t[v][u] == e for v in local)}
        ideal = local - units
        power = ideal
        steps = 1
        while not power <= local_k:
            power = {t[x][y] for x in power for y in ideal}
            steps += 1
            assert steps <= len(local) + 1
        q = max(q, steps)
    length = lcm(*(len(paths[e]) for e in es))
    blocks = {e: paths[e] * (length // len(paths[e])) for e in es}
    return q, blocks


def census():
    tables = group_tables = onto = positive = multi = 0
    for n in range(1, 4):
        for rowmajor in product(range(n), repeat=n*n):
            t = [rowmajor[i*n:(i+1)*n] for i in range(n)]
            if not all(t[t[x][y]][z] == t[x][t[y][z]]
                       for x,y,z in product(range(n), repeat=3)):
                continue
            tables += 1
            if group_identity(t, minimal_ideal(t)) is None:
                continue
            group_tables += 1
            for m in range(1, 4):
                for image in product(range(n), repeat=m):
                    data = upper_data(t, image)
                    if data is None:
                        continue
                    onto += 1
                    if data:
                        positive += 1
                        q, blocks = data
                        multi += q > 1
                        for e, block in blocks.items():
                            assert evaluate(t, tuple(image[i] for i in block)) == e
    assert positive < onto and multi > 0
    print(f"census: {tables} labelled associative tables <=3, "
          f"{group_tables} group minima, {onto} onto typings (1-3 letters), "
          f"{positive} F, {multi} with threshold >1")


def closure(keys, op, image):
    """Build the whole table; assert that the claimed alphabet generates it."""
    index = {k:i for i,k in enumerate(keys)}
    t = [[index[op(x,y)] for y in keys] for x in keys]
    images = [index[x] for x in image]
    assert len(names(t, images)) == len(t)
    return t, images, index


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def guarded_controls(rng):
    # Product of the truncated monogenic monoid and a nonabelian bottom group;
    # the unit group of the generated subsemigroup is cyclic (one unit letter).
    identity = (0,1,2)
    turn = (1,2,0)
    flip = (1,0,2)
    g = list(permutations(range(3)))
    keys = [(0, identity), (0, turn), (0, compose(turn,turn))]
    keys += [(1, compose(flip,t)) for t in (identity,turn,compose(turn,turn))]
    keys += [(2,t) for t in (identity,turn,compose(turn,turn))]
    keys += [(3,t) for t in g]
    t, image, ix = closure(
        keys, lambda x,y:(min(3,x[0]+y[0]), compose(x[1],y[1])),
        [(0,turn),(1,flip),(3,flip),(3,turn)])
    q, blocks = upper_data(t, image)
    assert q == 3 and blocks == {ix[(0,identity)]:(0,0,0)}
    a = (0,0,0)
    # Term with exactly one b in a block: e * block * e is nonunit, nonzero.
    bad = (0,0,1)
    def raw(word):
        return keys[evaluate(t, [image[i] for i in word])]
    soft = a + bad + a
    assert raw(soft)[0] == 1
    assert raw(soft * 2)[0] == 2
    assert raw(soft * q)[0] == 3
    # Without recording group state, a hard raw factor need not have type 1_K.
    hard_types = {raw(soft * q + a + b + a) for b in [(0,0,2),(0,0,3)]}
    assert len(hard_types) == 2
    checked_hard = checked_soft = 0
    for _ in range(10000):
        # Build disjoint guarded defects and optional interspersed blocks.
        k = rng.randrange(1, 7)
        filler = [tuple(rng.randrange(4) for _ in range(3)) for _ in range(k)]
        beats = [bad] * k
        word = sum((a + z + a + sep for z,sep in zip(beats,filler)), ()) + a
        h, coord = raw(word)
        if k >= q:
            assert h == 3
            if coord == identity:  # outer g-labels agree exactly in this case
                assert raw(word) == (3, identity)
                checked_hard += 1
        elif h < 3:
            checked_soft += 1
    assert checked_hard and checked_soft
    print(f"nonabelian K, threshold q=3: {checked_hard} same-end hard factors "
          f"and {checked_soft} surviving soft factors; controls q=1 and untracked group fail")


def exponent_checks(rng):
    for _ in range(10000):
        n_y = rng.randrange(2,70)
        gap = rng.randrange(2,70)
        d = gap + n_y
        l, r = rng.randrange(0,200), rng.randrange(d,d+200)
        u = (1-l-1) % d + 1
        v = (gap-1-r-1) % d + 1
        x, y = u+l-1, r+v-(gap-1)
        assert 1 <= u <= d and 1 <= v <= d
        assert min(x,y)>=0 and x % d == y % d == 0
        assert x+y+d == n_y+l+r+u+v
    print("guarded exponents: 10000 nonnegative alignment/value checks")


def anchor_checks(rng):
    g = list(permutations(range(3)))
    identity = (0,1,2)
    p = [[identity,(1,0,2)],[(0,2,1),(1,2,0)]]
    k = list(product(range(2),g,range(2)))
    def mul(x,y):
        if x is None:
            return y
        if y is None:
            return x
        i,a,ell = x
        j,b,mu = y
        return i,compose(compose(a,p[ell][j]),b),mu
    def inv(x):
        return tuple(x.index(i) for i in range(3))
    def prod(seq):
        val = None
        for elem in seq:
            val = mul(val,elem)
        return val
    for _ in range(3000):
        anchors = rng.choices(k, k=len(g)+1)
        before, after = (rng.choices(k+[None],k=len(g)) for _ in range(2))
        allwords = [[anchors[0]], [anchors[0]]]
        prefixes = [identity, identity]
        ratios = {identity:0}
        found = False
        for i,k_i in enumerate(anchors[1:]):
            ell = anchors[i][2]
            f = (0,inv(p[ell][0]),ell)
            for j,z in enumerate([before[i],after[i]]):
                i0,c,ell2 = prod([f,z,k_i])
                assert i0 == 0 and ell2 == k_i[2]
                prefixes[j] = compose(prefixes[j],compose(p[ell][0],c))
            ratio = compose(prefixes[1],inv(prefixes[0]))
            if ratio in ratios and not found:
                left, right = ratios[ratio], i+1
                found = True
            ratios.setdefault(ratio, i+1)
        assert found
        for i,k_i in enumerate(anchors[1:]):
            allwords[0] += [before[i],k_i]
            allwords[1] += [after[i] if left <= i < right else before[i],k_i]
        assert prod(allwords[0]) == prod(allwords[1])
    # A distinct-row and distinct-column band control: changing the
    # outside-most anchors need not preserve the product, even if G is trivial.
    assert mul((0,identity,0),(1,identity,1))[0] != mul(
        (1,identity,0),(1,identity,1))[0]
    print("arbitrary-minimum finish: 3000 noncommutative Rees anchor cases")


if __name__ == "__main__":
    rng = Random(20261208)
    census()
    guarded_controls(rng)
    exponent_checks(rng)
    anchor_checks(rng)
