#!/usr/bin/env python3
"""Finite cross-checks for Paper 11 proof exploration No. 5 and No. 10."""
from collections import deque
from itertools import combinations, product
import random


def mul(f, g):
    """First apply f, then g."""
    return tuple(g[i] for i in f)


def generated(actions):
    first = [()]
    names = {(): ()}  # special fresh start; no transformation is empty
    for p in first:
        for a, action in enumerate(actions):
            q = action if p == () else mul(p, action)
            if q not in names:
                names[q] = names[p] + (a,)
                first.append(q)
    del names[()]
    return names


def root(w):
    return next(w[:d] for d in range(1, len(w)+1)
                if len(w) % d == 0 and w == w[:d]*(len(w)//d))


def power(w, v):
    return bool(w) and len(w) % len(v) == 0 and w == v*(len(w)//len(v))


def product_oracle(actions, e, v):
    d = len(v)
    seen = {((), 0)}
    queue = [((), 0)]
    for p, i in queue:
        if p == e and i != 0:
            return True
        for a, action in enumerate(actions):
            pos = (i+1) % d if i != d and a == v[i] else d
            q = (action if p == () else mul(p, action), pos)
            if q not in seen:
                seen.add(q)
                queue.append(q)
    return False


def rooted_edges(actions, names, e, v):
    vertices = [(), *names]
    back = {p: [] for p in vertices}
    edges = []
    for p in vertices:
        for a, action in enumerate(actions):
            q = action if p == () else mul(p, action)
            back[q].append((p, a))
            edges.append((p, a, q))
    suffix = {e: ()}
    queue = [e]
    for q in queue:
        for p, a in back[q]:
            if p not in suffix:
                suffix[p] = (a,) + suffix[q]
                queue.append(p)
    for p, a, q in edges:
        if q in suffix:
            test = names.get(p, ()) + (a,) + suffix[q]
            if not power(test, v):
                found = ()
                for letter in test:
                    found = actions[letter] if not found else mul(found, actions[letter])
                assert found == e and len(test) <= 2*len(names)
                assert names[e] + test != test + names[e]
                return len(test)
    return 0


def pair_witnesses(actions):
    """SCC criterion via full reachability, a small-instance implementation."""
    n = len(actions[0])
    states = list(product(range(n), repeat=2))
    adj = {p: [(f[p[0]], f[p[1]]) for f in actions] for p in states}
    reach = {}
    for p in states:
        reach[p] = reached = {p}
        queue = [p]
        for q in queue:
            for r in adj[q]:
                if r not in reached:
                    reached.add(r)
                    queue.append(r)
    failure = False
    for p in states:
        if p[0] != p[1] and any(i == j for i, j in reach[p]):
            if sum(p in reach[q] for q in adj[p]) > 1:
                failure = True
    return failure


def table_tests():
    witness_max = 0
    count = ids = failures = 0
    rng = random.Random(11)
    for n in range(1, 5):
        all_actions = list(product(range(n), repeat=n))
        action_lists = (list(product(all_actions, repeat=1)) +
                        list(product(all_actions, repeat=2)) +
                        list(product(all_actions, repeat=3))) if n <= 3 else [
                            tuple(rng.choice(all_actions) for _ in range(k))
                            for k in (1, 2, 3, 4) for _ in range(100)]
        for actions in action_lists:
            names = generated(actions)
            failures_here = False
            for e in names:
                if mul(e, e) != e or all(len(set(mul(e, mul(t, e)))) == len(set(e)) for t in names):
                    continue
                ids += 1
                v = root(names[e])
                witness_len = rooted_edges(actions, names, e, v)
                witness_max = max(witness_max, witness_len)
                expected = product_oracle(actions, e, v)
                assert bool(witness_len) == expected
                failures_here |= expected
            assert pair_witnesses(actions) == failures_here
            count += 1
            failures += failures_here
    print(f'action lists {count}; failing {failures}; bad-idempotent fibres {ids}; '
          f'max edge-test witness length {witness_max}')


def hard_instance(dag, start, target):
    """Two edge letters and one reset; o, trap, done are fresh."""
    o = len(dag)
    trap, done = o+1, o+2
    step = []
    for letter in (0, 1):
        f = [done if i == target else (outs[letter] if len(outs)>letter else trap)
             for i, outs in enumerate(dag)]
        f.extend([o if letter == 0 else start, trap, done])
        step.append(tuple(f))
    step.append((o,)*(o+2) + (done,))
    return step


def hardness_tests():
    count = reachable = 0
    for n in range(1, 6):
        successors = [list(combinations(range(i+1, n), 1)) +
                      list(combinations(range(i+1, n), 2)) + [()] for i in range(n)]
        for dag in product(*successors):
            for i0, target in product(range(n), repeat=2):
                seen = {i0}
                for i in range(i0, n):
                    if i in seen:
                        seen.update(dag[i])
                r = target in seen
                assert pair_witnesses(hard_instance(dag, i0, target)) == r
                count += 1
                reachable += r
    print(f'binary DAG (graph, source, target) instances {count}; reachable {reachable}')


if __name__ == '__main__':
    table_tests()
    hardness_tests()
