"""Finite affine-cancellation regression; Python standard library only.

Enumerate normalized coefficient tuples of linear terms built from every
affine operation of arity at most two through the stated depth. Constants
are immaterial to switching: composing f of arity one or two contributes
only its endomorphisms to the new coefficient tuple, in path order.
Suppressing ground-only subterms is exact for these tuples because an
arbitrary unary affine operation is allowed. Independent input pairs for
coordinate i realize exactly the image of its coefficient endomorphism as
switch differences. Enumerating image tuples and all differences thus checks
all input pairs without rechecking duplicates. This is not a proof of the
universal bound.
"""
from itertools import product


def check(name, moduli, davenport, depth):
    carrier = tuple(product(*(range(m) for m in moduli)))
    size = len(carrier)
    ix = {x: i for i, x in enumerate(carrier)}
    add = [[ix[tuple((a+b) % m for a, b, m in zip(u, v, moduli, strict=True))]
            for v in carrier] for u in carrier]
    # Canonical tuple representation: image of each group element.
    endos = tuple(f for f in product(range(size), repeat=size)
                  if all(f[add[a][b]] == add[f[a]][f[b]]
                         for a in range(size) for b in range(size)))
    eid = {g: i for i, g in enumerate(endos)}
    comp = tuple(tuple(eid[tuple(f[x] for x in g)] for g in endos)
                 for f in endos)
    images = [tuple(sorted(set(g))) for g in endos]
    identity = eid[tuple(range(size))]

    coeff = {1: {(identity,)}}
    for _ in range(depth):
        scaled = {
            n: [set(tuple(row[i] for i in s) for s in seqs) for row in comp]
            for n, seqs in coeff.items()
        }
        next_coeff = {n: set().union(*variants) for n, variants in scaled.items()}
        for i, left in scaled.items():
            for j, right in scaled.items():
                if i+j <= davenport:
                    dest = next_coeff.setdefault(i+j, set())
                    # The binary root coefficients are independently chosen.
                    for a in set().union(*left):
                        for b in set().union(*right):
                            dest.add(a+b)
        coeff = next_coeff

    maximum, best = 0, None
    for n, seqs in sorted(coeff.items()):
        assert len(seqs) == len(endos) ** n
        img = {tuple(images[i] for i in s) for s in seqs}
        seen = set()
        for values in img:
            seen.update(product(*values))
        count = 0
        for diffs in sorted(seen):
            if all(sum_mask(add, diffs, mask) != 0 for mask in range(1, 1 << n)):
                count += 1
                if n > maximum:
                    maximum, best = n, diffs
        print(f"{name}: depth<={depth} arity={n}, coefficient tuples={len(seqs)}, "
              f"image tuples={len(img)}, difference tuples={len(seen)}, fully sensitive={count}")
    assert maximum == davenport - 1 and max(coeff) >= davenport
    # Identity coefficients (a sum) and all-zero base realize this witness.
    print(f"{name}: D={davenport}, maximum={maximum}; "
          f"witness p(y)=sum(y_i), base=0, alt={tuple(carrier[i] for i in best)}")


def sum_mask(add, diffs, mask):
    out = 0
    for i, x in enumerate(diffs):
        if mask & (1 << i):
            out = add[out][x]
    return out


if __name__ == "__main__":
    for args in (("Z3", (3,), 3, 2), ("Z4", (4,), 4, 2),
                 ("Z2^2", (2, 2), 3, 2), ("Z5", (5,), 5, 3)):
        check(*args)
