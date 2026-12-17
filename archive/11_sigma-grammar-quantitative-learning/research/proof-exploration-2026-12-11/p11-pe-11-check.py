"""Exhaustive small regression: positive normalization and epsilon."""
from itertools import product

A, B, X = 0, 1, 2
rows = (("", "a", "b"), ("", "a", "b"),
        ("", "a", "b", (A,), (B,), (A, A), (A, B), (B, B)))
choices = [[tuple(r for i, r in enumerate(row) if mask & (1 << i))
            for mask in range(1 << len(row))] for row in rows]

def ty(w):
    return "fresh identity" if not w else int("b" in w)

def lang(rules):
    derivs = []
    for label, rs in enumerate(rules):
        vals = set()
        for rule in rs:
            if isinstance(rule, str):
                vals.add((rule, frozenset({(label, ty(rule))})))
            else:
                for children in product(*(derivs[i] for i in rule)):
                    w = ''.join(c[0] for c in children)
                    labels = frozenset().union(*(c[1] for c in children), {(label, ty(w))})
                    vals.add((w, labels))
        derivs.append(vals)
    return derivs

def positive(rules, nullable):
    return tuple(tuple({out for rule in rs for out in omit(rule, nullable) if out})
                 for rs in rules)

def omit(rule, nullable):
    if isinstance(rule, str):
        yield rule
    else:
        for drops in product(*(range(2) if nullable[i] else range(1) for i in rule)):
            yield tuple(i for i,d in zip(rule,drops) if not d)

def contexts(test, words):
    return {(w[:i], w[i+len(test):]) for w in words
            for i in range(len(w)-len(test)+1) if w[i:i+len(test)] == test}

count = only_empty = 0
for rs in product(*choices):
    old = lang(rs)
    old_w = [{w for w,_ in ds} for ds in old]
    new = lang(positive(rs, ["" in ws for ws in old_w]))
    new_w = [{w for w,_ in ds} for ds in new]
    assert new_w == [ws-{""} for ws in old_w]
    old_pairs = {t for w, pairs in old[X] if w for t in pairs if t[1] != ty("")}
    new_pairs = {t for _, pairs in new[X] for t in pairs}
    assert old_pairs == new_pairs
    for word in ("a", "b", "aa", "ab", "ba", "bb"):
        assert contexts(word, old_w[X]) == contexts(word, new_w[X])
    count += 1
    only_empty += old_w[X] == {""}
assert only_empty
print(f"{count} finite grammars checked; {only_empty} had target {{epsilon}}")
