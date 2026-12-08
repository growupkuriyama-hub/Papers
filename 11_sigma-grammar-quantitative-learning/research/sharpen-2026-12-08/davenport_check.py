"""Finite regression for the ordered identity-subsequence bound."""
from itertools import permutations, product


def ordered_free(mul, size, identity, length):
    """Enumerate zero-product-free sequences by their subsequence products.

    When appending a, the new nonempty subsequence products are a and p*a
    for old nonempty products p. Prune exactly prefixes containing identity:
    no extension of such a prefix is product-free.
    """
    count, first = 0, None

    def visit(word, products):
        nonlocal count, first
        if len(word) == length:
            count += 1
            if first is None:
                first = word
            return
        for a in range(size):
            new = {a} | products | {mul[p][a] for p in products}
            if identity not in new:
                visit(word + (a,), new)

    visit((), set())
    return count, first


def check_binary():
    for nu in range(1, 5):
        q = 1 << nu
        table = [[a ^ b for b in range(q)] for a in range(q)]
        count, witness = ordered_free(table, q, 0, nu)
        # Independently test the exhibited witness by expanding every subset.
        assert count and witness is not None
        for bits in product((0, 1), repeat=nu):
            if any(bits):
                xor = 0
                for branch, v in zip(bits, witness, strict=True):
                    if branch:
                        xor ^= v
                assert xor != 0
        assert ordered_free(table, q, 0, nu + 1) == (0, None)
        print(f"F2^{nu}: length {nu+1} all {q**(nu+1):,} words covered; "
              f"length {nu} zero-product-free={count:,}, witness={witness}")


def check_sym3():
    elements = tuple(permutations(range(3)))
    table = [[elements.index(tuple(a[b[i]] for i in range(3)))
              for b in elements] for a in elements]
    unit = elements.index((0, 1, 2))
    for n in range(1, len(elements) + 1):
        count, witness = ordered_free(table, len(elements), unit, n)
        print(f"Sym(3): length {n} zero-product-free={count}/{len(elements)**n}")
        if not count:
            assert n <= len(elements) and previous is not None
            for bits in product((0, 1), repeat=n-1):
                if any(bits):
                    accum = unit
                    for branch, g in zip(bits, previous, strict=True):
                        if branch:
                            accum = table[accum][g]
                    assert accum != unit
            print(f"Sym(3): ordered D*={n} vs group order {len(elements)}; "
                  f"length {n-1} witness="
                  f"{tuple(tuple(i+1 for i in elements[g]) for g in previous)}")
            break
        previous = witness
    else:
        raise AssertionError("D* exceeds the group order")


if __name__ == "__main__":
    check_binary()
    check_sym3()
