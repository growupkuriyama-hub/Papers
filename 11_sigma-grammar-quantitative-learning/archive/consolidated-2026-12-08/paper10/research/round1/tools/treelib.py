"""Exact tools for Paper 10 round 1 (no floating point; Python ints).

Trees are nested tuples: (label, child1, ..., childk).  Leaves: (label,).
Contexts use the special label HOLE = ('□',).
An algebra is a dict label -> function(*args) on hashable carrier values.
An RTG is (start, rules) with rules: list of (lhs, label, [child nonterminals]).
"""
from itertools import product
from collections import defaultdict
import heapq

HOLE = ('□',)


def size(t):
    return 1 + sum(size(c) for c in t[1:])


def ev(alg, t):
    return alg[t[0]](*[ev(alg, c) for c in t[1:]])


def subtrees(t, acc=None):
    if acc is None:
        acc = []
    acc.append(t)
    for c in t[1:]:
        subtrees(c, acc)
    return acc


def occurrences(t):
    """yield (subtree, context) for every node of t (context has one HOLE)."""
    yield t, HOLE
    for j, c in enumerate(t[1:]):
        for s, ctx in occurrences(c):
            yield s, t[:1 + j] + (ctx,) + t[2 + j:]


def plug(c, t):
    if c == HOLE:
        return t
    return c[:1] + tuple(plug(x, t) for x in c[1:])


# ---------------------------------------------------------------- witness sizes
def typed_min_sizes(rules, alg, carrier=None):
    """d[(A,p)] = min size of t in L(A) with h(t)=p; exact (Knuth/Dijkstra on
    the product hypergraph, sizes are positive ints).  Also returns a
    representative tree for each realized pair."""
    d, rep = {}, {}
    by_child = defaultdict(list)
    for i, (A, f, ch) in enumerate(rules):
        for B in set(ch):
            by_child[B].append(i)
    pq = []
    cnt = 0
    for i, (A, f, ch) in enumerate(rules):
        if not ch:
            p = alg[f]()
            cnt += 1
            heapq.heappush(pq, (1, cnt, A, p, (f,)))
    while pq:
        s, _, A, p, t = heapq.heappop(pq)
        if (A, p) in d:
            continue
        d[(A, p)] = s
        rep[(A, p)] = t
        # relax every rule using A as a child: combine finalized child pairs
        for i in by_child[A]:
            B, f, ch = rules[i]
            opts = []
            for C in ch:
                opts.append([(q, d[(C, q)]) for (C2, q) in list(d) if C2 == C])
            for combo in product(*opts):
                if not any(ch[j] == A and combo[j][0] == p for j in range(len(ch))):
                    continue
                val = alg[f](*[c[0] for c in combo])
                if (B, val) in d:
                    continue
                tot = 1 + sum(c[1] for c in combo)
                tree = (f,) + tuple(rep[(ch[j], combo[j][0])] for j in range(len(ch)))
                cnt += 1
                heapq.heappush(pq, (tot, cnt, B, val, tree))
    return d, rep


def untyped_min_sizes(rules):
    triv = defaultdict(lambda: (lambda *a: 0))
    d, rep = typed_min_sizes(rules, triv)
    return {A: s for (A, _), s in d.items()}, {A: t for (A, _), t in rep.items()}


def theta_tau(rules, alg):
    du, _ = untyped_min_sizes(rules)
    dt, _ = typed_min_sizes(rules, alg)
    return max(du.values()), max(dt.values()), len(dt)


# ---------------------------------------------------------------- enumeration
def enumerate_lang(rules, start, maxsize):
    """All trees of L(start) of size <= maxsize (exact, by DP on size)."""
    nts = {A for A, _, _ in rules}
    L = {A: defaultdict(set) for A in nts}   # L[A][s] = trees of size s
    for s in range(1, maxsize + 1):
        for A, f, ch in rules:
            k = len(ch)
            if k == 0:
                if s == 1:
                    L[A][1].add((f,))
                continue
            # distribute s-1 among k children
            def rec(j, rem, acc):
                if j == k:
                    if rem == 0:
                        yield acc
                    return
                for sj in range(1, rem - (k - j - 1) + 1):
                    for t in L[ch[j]][sj]:
                        yield from rec(j + 1, rem - sj, acc + (t,))
            for kids in rec(0, s - 1, ()):
                L[A][s].add((f,) + kids)
    out = set()
    for s in range(1, maxsize + 1):
        out |= L[start][s]
    return out


# ---------------------------------------------------------------- learner B1
def learner(S, alg):
    """Set-driven typed reconstruction operator B_h of the paper.
    Returns (starts, rules) over class ids."""
    S = set(S)
    subs = set()
    for t in S:
        subs.update(subtrees(t))
    parent = {t: t for t in subs}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    groups = defaultdict(list)
    for t in S:
        for s, ctx in occurrences(t):
            groups[(ctx, ev(alg, s))].append(s)
    for g in groups.values():
        r0 = find(g[0])
        for s in g[1:]:
            parent[find(s)] = r0
    cid = {}
    roots = {}
    for t in subs:
        r = find(t)
        roots.setdefault(r, len(roots))
        cid[t] = roots[r]
    rules = set()
    for t in subs:
        rules.add((cid[t], t[0], tuple(cid[c] for c in t[1:])))
    starts = {cid[t] for t in S}
    return starts, sorted(rules)


def multi_start_lang(starts, rules, maxsize):
    out = set()
    rl = [(A, f, list(ch)) for A, f, ch in rules]
    for s in starts:
        out |= enumerate_lang(rl, s, maxsize)
    return out


def is_finite_lang(starts, rules):
    """True iff the RTG (multiple starts) generates finitely many trees."""
    rl = [(A, f, list(ch)) for A, f, ch in rules]
    du, _ = untyped_min_sizes(rl)
    prod = set(du)
    # reachable productive graph
    edges = defaultdict(set)
    for A, f, ch in rl:
        if A in prod and all(c in prod for c in ch):
            for c in ch:
                edges[A].add(c)
    reach, stack = set(), [s for s in starts if s in prod]
    while stack:
        x = stack.pop()
        if x in reach:
            continue
        reach.add(x)
        stack.extend(edges[x])
    # cycle detection
    color = {}

    def dfs(x):
        color[x] = 1
        for y in edges[x]:
            if y not in reach:
                continue
            if color.get(y) == 1:
                return True
            if color.get(y) is None and dfs(y):
                return True
        color[x] = 2
        return False
    return not any(color.get(x) is None and dfs(x) for x in reach)


# ---------------------------------------------------------------- substitutability (finite L)
def check_typed_substitutable_finite(L, alg):
    """Exact check for finite L: D_L(t) for every subtree t of L (only those can
    have nonempty distribution).  Returns list of violating pairs."""
    D = defaultdict(set)
    for t in L:
        for s, ctx in occurrences(t):
            D[s].add(ctx)
    byctx = defaultdict(list)
    for s, cs in D.items():
        for c in cs:
            byctx[(c, ev(alg, s))].append(s)
    bad = []
    seen = set()
    for (c, p), ss in byctx.items():
        for u in ss[1:]:
            key = (ss[0], u)
            if key in seen:
                continue
            seen.add(key)
            if D[ss[0]] != D[u]:
                bad.append((ss[0], u, p))
    return bad, D


# ---------------------------------------------------------------- refined grammar, char sample (B2)
def refined_trim(rules, start, alg, carrier):
    d, rep = typed_min_sizes(rules, alg)
    R = []
    for A, f, ch in rules:
        for ps in product(carrier, repeat=len(ch)):
            if all((ch[j], ps[j]) in d for j in range(len(ch))):
                p = alg[f](*ps)
                R.append(((A, p), f, [(ch[j], ps[j]) for j in range(len(ch))]))
    starts = [(start, p) for p in carrier if (start, p) in d]
    # reachability
    reach, stack = set(), list(starts)
    adj = defaultdict(list)
    for x, f, ch in R:
        adj[x].append((f, ch))
    while stack:
        x = stack.pop()
        if x in reach:
            continue
        reach.add(x)
        for f, ch in adj[x]:
            stack.extend(ch)
    R = [r for r in R if r[0] in reach]
    return starts, R, rep, reach


def char_sample(rules, start, alg, carrier):
    starts, R, rep, reach = refined_trim(rules, start, alg, carrier)
    # shortest access contexts via BFS over states (path length = #steps)
    ctx = {}
    from collections import deque
    dq = deque()
    for s in starts:
        ctx[s] = HOLE
        dq.append(s)
    while dq:
        x = dq.popleft()
        for y, f, ch in R:
            if y != x:
                continue
            for j, c in enumerate(ch):
                if c in ctx:
                    continue
                kids = tuple(HOLE if i == j else rep[ch[i]] for i in range(len(ch)))
                ctx[c] = plug(ctx[x], (f,) + kids)
                dq.append(c)
    K = set()
    for x in reach:
        K.add(plug(ctx[x], rep[x]))
    for x, f, ch in R:
        K.add(plug(ctx[x], (f,) + tuple(rep[c] for c in ch)))
    return K, len(reach), len(R)


# ---------------------------------------------------------------- exact language comparison
def det_states(rules_nd, starts, alphabet):
    """Bottom-up subset construction for an RTG (multiple starts).
    Returns transition function on reachable subsets."""
    by = defaultdict(list)
    for A, f, ch in rules_nd:
        by[(f, len(ch))].append((A, tuple(ch)))
    states = set()
    trans = {}
    changed = True
    while changed:
        changed = False
        for (f, k) in alphabet:
            for args in product(list(states), repeat=k):
                key = (f, args)
                if key in trans:
                    continue
                res = frozenset(A for A, ch in by[(f, k)]
                                if all(ch[j] in args[j] for j in range(k)))
                trans[key] = res
                if res not in states:
                    states.add(res)
                    changed = True
    return states, trans


def lang_equal_with_reference(H_starts, H_rules, ref_rules, ref_start, alphabet):
    """Exact test L(H) == L(ref) via joint bottom-up subset construction."""
    rules = [(('H', A), f, [('H', c) for c in ch]) for A, f, ch in H_rules] + \
            [(('R', A), f, [('R', c) for c in ch]) for A, f, ch in ref_rules]
    states, trans = det_states(rules, None, alphabet)
    hs = {('H', s) for s in H_starts}
    rs = ('R', ref_start)
    for S in states:
        inH = bool(hs & S)
        inR = rs in S
        if inH != inR:
            return False, S
    return True, None


def max_tree_size(rules, start):
    """Exact maximum size of a tree in L(start) for a grammar whose reachable
    productive part is acyclic (finite language); raises if cyclic."""
    du, _ = untyped_min_sizes(rules)
    R = [(x, f, ch) for x, f, ch in rules if x in du and all(c in du for c in ch)]
    memo, onstack = {}, set()
    def mx(X):
        if X in memo: return memo[X]
        if X in onstack: raise ValueError('cyclic: infinite language')
        onstack.add(X)
        best = max(1 + sum(mx(c) for c in ch) for x, f, ch in R if x == X)
        onstack.discard(X); memo[X] = best
        return best
    return mx(start)
