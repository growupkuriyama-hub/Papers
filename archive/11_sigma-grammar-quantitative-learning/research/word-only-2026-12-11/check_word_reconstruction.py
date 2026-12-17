"""Small finite regressions for word-only reconstruction, not a proof."""
from itertools import product


def words(limit):
    return tuple("".join(x) for n in range(limit + 1) for x in product("ab", repeat=n))


def powerset(xs):
    for mask in range(1 << len(xs)):
        yield {word for i, word in enumerate(xs) if mask & (1 << i)}


def factor_contexts(language):
    result = {}
    for w in language:
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                result.setdefault(w[i:j], set()).add((w[:i], w[j:]))
    return result


def substitutable(language, typ):
    factors = factor_contexts(language)
    return all(
        typ(u) != typ(v) or not (p & q) or p == q
        for u, p in factors.items() for v, q in factors.items()
    )


def reconstruct(data, typ, cap):
    fac = factor_contexts(data)
    parent = {w: w for w in fac}

    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u

    for u, us in fac.items():
        for v, vs in fac.items():
            if typ(u) == typ(v) and us & vs:
                parent[root(u)] = root(v)
    yields = {root(w): set() for w in fac}
    for w in fac:
        if len(w) <= 1:
            yields[root(w)].add(w)
    rules = {(root(w), root(w[:i]), root(w[i:]))
             for w in fac for i in range(len(w) + 1)}
    changed = True
    while changed:
        changed = False
        for x, y, z in rules:
            extra = {u + v for u in yields[y] for v in yields[z] if len(u) + len(v) <= cap}
            if extra - yields[x]:
                yields[x].update(extra)
                changed = True
    return set().union(*(yields[root(w)] for w in data))


def run():
    typings = [lambda w: (bool(w),),
               lambda w: (bool(w), w.count("b") % 2),
               lambda w: (bool(w), "b" in w)]
    target_count = sample_count = 0
    for typ in typings:
        for language in powerset(words(2)):
            if not substitutable(language, typ):
                continue
            target_count += 1
            for data in powerset(sorted(language)):
                hypothesis = reconstruct(data, typ, 4)
                assert data <= hypothesis <= language, (language, data, hypothesis)
                if data == language:
                    assert hypothesis == language
                sample_count += 1
    assert reconstruct({"a", "aa", ""}, typings[0], 6) == {"a" * n for n in range(7)}
    assert not substitutable({"aa", "ab", "bb"}, typings[0])
    assert "ba" in reconstruct({"aa", "ab", "bb"}, typings[0], 2)
    print(f"PASS: {target_count} typed finite targets, {sample_count} finite-data checks.")
    print("PASS: empty-word/recursive reconstruction and non-substitutable negative control.")


if __name__ == "__main__":
    run()
