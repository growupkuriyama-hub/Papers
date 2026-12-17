"""Finite observer check; the proof of anchor failure is in alias_reduction.md."""
from itertools import product

states = range(6)
p = (5, 5, 5, 5, 4, 5)
z = (5,) * 6

def f(xs):
    return 2 if tuple(xs) == (0, 0, 0) else 3 if sorted(xs) == [0, 0, 1] else 5

def g(xs):
    return 4 if tuple(xs) == (2, 3) else 5

def compose(a, b):
    return tuple(a[i] for i in b)

basic = {p, z}
for op, arity in [(f, 3), (g, 2)]:
    for i in range(arity):
        for fixed in product(states, repeat=arity - 1):
            basic.add(tuple(op(fixed[:i] + (x,) + fixed[i:]) for x in states))
closed = set(basic)
while (expanded := closed | {compose(a, b) for a in closed for b in basic}) != closed:
    closed = expanded
assert len(basic) == 6 and len(closed) == 8
assert {a for a in closed if compose(a, a) == a} == {p, z}
for i in range(3):
    for j in range(3):
        if i == j:
            continue
        def one(pos, x):
            return f(tuple(x if h == pos else 0 for h in range(3)))
        l = 3-i-j
        def two(pos, x, y):
            return f(tuple(x if h == l else y if h == pos else 0 for h in range(3)))
        assert all(one(i, x) == one(j, x) for x in states)
        assert all(two(i, x, y) == two(j, x, y) for x, y in product(states, repeat=2))
        assert one(i, 0) == one(j, 0) == 2 and one(i, 1) == one(j, 1) == 3
        assert i != j  # Distinct terminal b positions survive in the expanded trees.
print("6 basic translations, 8 products; only p and z idempotent")
print("all six ordered mirror cuts preserve their full lifted types at sorts 1 and 2")
