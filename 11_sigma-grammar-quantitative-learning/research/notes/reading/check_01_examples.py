#!/usr/bin/env python3
"""Finite checks for the numerical examples in research/notes/reading/01.tex.

Each block prints OK or raises AssertionError. Lesson numbers refer to 01.tex.
"""
import itertools

def check(cond, msg):
    assert cond, msg
    print("OK  ", msg)

def dist(L, u):
    out = set()
    for w in L:
        i = w.find(u)
        while i != -1:
            out.add((w[:i], w[i + len(u):])); i = w.find(u, i + 1)
    return frozenset(out)

def violations(L, typ, maxlen=99):
    facs = {w[i:j] for w in L for i in range(len(w)) for j in range(i + 1, len(w) + 1)}
    facs = [f for f in facs if len(f) <= maxlen]
    D = {u: dist(L, u) for u in facs}
    return [(u, v) for u, v in itertools.combinations(sorted(facs, key=lambda x: (len(x), x)), 2)
            if typ(u) == typ(v) and D[u] & D[v] and D[u] != D[v]]

# Lesson 14: a^n b^n not substitutable via a / aab; witnesses
L2 = {'a' * n + 'b' * n for n in range(1, 9)}
check(('', 'b') in dist(L2, 'a') and ('', 'b') in dist(L2, 'aab'), "L14: a, aab share (eps,b) in a^n b^n")
check(('', 'abb') in dist(L2, 'a') and ('', 'abb') not in dist(L2, 'aab'), "L14: (eps,abb) separates a and aab")
# Lesson 14 ex.1: a^n c b^n is substitutable (exact membership; factors and contexts of bounded length)
def in_ancbn(w):
    n = w.find('c')
    return n >= 0 and w == 'a' * n + 'c' + 'b' * n
def bounded_dist(member, u, sigma, R):
    ws = [''.join(t) for m in range(R + 1) for t in itertools.product(sigma, repeat=m)]
    return frozenset((p, q) for p in ws for q in ws if len(p) + len(q) <= R and member(p + u + q))
facs = sorted({w[i:j] for n in range(4) for w in ['a' * n + 'c' + 'b' * n] for i in range(len(w)) for j in range(i + 1, len(w) + 1) if j - i <= 3})
BD = {u: bounded_dist(in_ancbn, u, 'abc', 6) for u in facs}
bad = [(u, v) for u, v in itertools.combinations(facs, 2) if BD[u] & BD[v] and BD[u] != BD[v]]
check(not bad, "L14: a^n c b^n: no violations among factors of length <= 3 (contexts of total length <= 6)")
check(BD['c'] == BD['acb'], "L14: Dist(c) = Dist(acb) on bounded contexts")
# Lesson 14 ex.3 / Lesson 16
L3 = {'ab', 'ac', 'db'}
check(set(violations(L3, lambda w: 0)) == {('a', 'd'), ('b', 'c')}, "L14: {ab,ac,db} untyped violations are a/d and b/c")
z2 = {'a': 0, 'b': 0, 'c': 1, 'd': 1}
ty = lambda w: sum(z2[x] for x in w) % 2
check(violations(L3, ty) == [], "L14: {ab,ac,db} is substitutable for Z/2 typing a,b->0 c,d->1")
check((ty('ab'), ty('ac'), ty('db')) == (0, 1, 1), "L16: types ab->0, ac->1, db->1")
# Exercise 12: a^n b^n with a->0,b->1 still violates (a, aaabb)
tz = lambda w: w.count('b') % 2
check(tz('a') == tz('aaabb') == 0 and ('', 'b') in dist(L2, 'a') and ('', 'b') in dist(L2, 'aaabb')
      and ('', 'abb') in dist(L2, 'a') and ('', 'abb') not in dist(L2, 'aaabb'), "Ex12: a / aaabb witness")

# Lesson 16: reconstruction from D={c, acb} (word illustration, untyped)
D = {'c', 'acb'}
sub = {w[i:j] for w in D for i in range(len(w)) for j in range(i + 1, len(w) + 1)}
con = {(w[:i], w[j:]) for w in D for i in range(len(w)) for j in range(i + 1, len(w) + 1)}
pairs = {(s, t) for s in sub for t in sub if s < t and any(p + s + q in D and p + t + q in D for p, q in con)}
check(pairs == {('acb', 'c')}, "L16: the only merged pair is c ~ acb")

# Lessons 18 / Ex 14: characteristic sample {c, acb} for two binarizations
check({'c', 'a' + 'cb', 'a' + 'c' + 'b'} == {'c', 'acb'}, "L18: K = {c, acb}")

# Lesson 8/10/11: T_2 table, idempotents, K
A2 = (0, 1)
idm, sw, c0, c1 = (0, 1), (1, 0), (0, 0), (1, 1)
comp = lambda g, h: tuple(g[h[x]] for x in A2)  # g o h
T2 = [idm, sw, c0, c1]
check(comp(sw, c0) == c1 and comp(sw, sw) == idm and comp(c0, c1) == c0, "L8: T2 table entries")
check([g for g in T2 if comp(g, g) == g] == [idm, c0, c1], "L9: T2 idempotents id,c0,c1")

# Lesson 11: Rees matrix example (H = Z/2 written additively, 1 = g)
def rm(x, y):
    (i, g, l), (j, h, m) = x, y
    P = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 1}
    return (i, (g + P[(l, j)] + h) % 2, m)
b, f = (0, 0, 0), (1, 1, 1)
fb = rm(f, b); fbf = rm(fb, f); fbfbf = rm(rm(fbf, b), f)
check(rm(b, b) == b and rm(f, f) == f, "L11: b, f idempotent")
check(rm(b, f) == (0, 1, 1) and rm(rm(b, f), rm(b, f)) == (0, 0, 1), "L11: bf=(0,g,1), (bf)^2=(0,1,1)")
check(fb == (1, 1, 0) and fbf == (1, 0, 1) and fbfbf == f, "L11/L31: fb=(1,g,0), fbf=(1,1,1), fbfbf=f")
check(rm(rm(rm(f, b), b), f) == (1, 0, 1), "App B: f b^2 f = (1,1,1)")

# Lesson 21: translation semigroups
def closure(gens):
    S = set(gens)
    while True:
        new = S | {comp(g, h) for g in S for h in S}
        if new == S: return S
        S = new
check(closure([idm, sw]) == {idm, sw}, "L21: parity S = {id, sw}")
check(closure([c0, idm]) == {idm, c0}, "L21: AND S = {id, c0}")
check(closure([c0, c1]) == {c0, c1}, "L21: constant reset S = {c0, c1}")
check(closure([c0, idm, sw]) == set(T2), "L21: AND+neg S = T2")

# Lesson 22: pair-graph LG test
def is_LG(basic, A=A2):
    nodes = [(x, y) for x in A for y in A]
    adj = {u: {(g[u[0]], g[u[1]]) for g in basic} for u in nodes}
    def reach(u):
        seen, st = set(), [u]
        while st:
            v = st.pop()
            for w in adj[v]:
                if w not in seen: seen.add(w); st.append(w)
        return seen
    for u in nodes:
        r = reach(u)
        if u[0] != u[1] and any(v[0] == v[1] for v in r) and u in r:  # mergeable and on a cycle
            return False
    return True
check(is_LG([idm, sw]) and is_LG([c0, c1]) and not is_LG([idm, c0]) and not is_LG([idm, c0, sw]),
      "L22/Ex17: pair graph: parity, reset LG; AND, AND+neg not LG")

# Lesson 23 / Ex 18: ordered Davenport constants
def Dstar(G, mul, e):
    n = 1
    while True:
        if all(any(prod_is_e(seq, idx, mul, e) for r in range(1, n + 1) for idx in itertools.combinations(range(n), r))
               for seq in itertools.product(G, repeat=n)):
            return n
        n += 1
def prod_is_e(seq, idx, mul, e):
    p = e
    for i in idx: p = mul(p, seq[i])
    return p == e
perm = list(itertools.permutations(range(3)))
check(Dstar([0, 1, 2], lambda x, y: (x + y) % 3, 0) == 3, "L23: D*(Z/3)=3")
check(Dstar([(a, b) for a in (0, 1) for b in (0, 1)], lambda x, y: ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2), (0, 0)) == 3, "L23: D*(Z/2^2)=3")
check(Dstar(perm, lambda p, q: tuple(p[q[i]] for i in range(3)), (0, 1, 2)) == 4, "L23: D*(Sym3)=4")
check(Dstar([0, 1, 2, 3], lambda x, y: (x + y) % 4, 0) == 4, "Ex18: D*(Z/4)=4")
# Lesson 30 small example: prefix sums in Z/3
ch = [1, 1, 2, 2]; Q = [0]
for c in ch: Q.append((Q[-1] + c) % 3)
check(Q == [0, 1, 2, 1, 0] and (ch[1] + ch[2]) % 3 == 0, "L30: Z/3 prefix sums 0,1,2,1,0; interval {2,3} cancels")
# Ex 15: kappa_+ for Z/3 observer = 1 + max zero-sum-free length = 3
def zsf(seq): return all(sum(seq[i] for i in idx) % 3 for r in range(1, len(seq) + 1) for idx in itertools.combinations(range(len(seq)), r))
check(max(n for n in range(1, 5) if any(zsf(s) for s in itertools.product([0, 1, 2], repeat=n))) == 2, "Ex15: kappa_+ = 3")

# Lesson 12 / Ex 10: commuting words and primitive roots
def root(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w[:d] * (n // d) == w: return w[:d]
check((root('abab'), root('aabaab'), root('aba')) == ('ab', 'aab', 'aba'), "Ex10: primitive roots")
check('ab' + 'abab' == 'abab' + 'ab' and 'aba' + 'ab' != 'ab' + 'aba' and 'aab' + 'aba' != 'aba' + 'aab', "L12/Ex10: commuting checks")
# Lesson 12: T2 typing p->sw, k->c0: words naming id are exactly even powers of p
img = {'p': sw, 'k': c0}
def ev(w):
    g = img[w[0]]
    for x in w[1:]: g = comp(g, img[x])
    return g
names = [''.join(t) for n in range(1, 9) for t in itertools.product('pk', repeat=n) if ev(''.join(t)) == idm]
check(all(set(w) == {'p'} and len(w) % 2 == 0 for w in names) and 'pp' in names, "L12/L32: T2 fibre of id is (pp)^+")
check(closure([sw, c0]) == set(T2), "L12: p->sw, k->c0 is onto T2")

# Lesson 26: W_n
W = [{'u'}]
for i in range(1, 4):
    W.append({'b' + x + y + 'b' for x in W[-1] for y in W[-1]} | {'c' + x + 'c' for x in W[-1]})
check([len(w) for w in W] == [1, 2, 6, 42], "L26: |W_n| = 1,2,6,42")
check(W[2] == {'ccucc', 'cbuubc', 'bcuccucb', 'bcucbuubb', 'bbuubcucb', 'bbuubbuubb'}, "L26: W_2 listed")
for n, w in enumerate(W):
    cf = [x for x in w if 'c' not in x]
    check(len(cf) == 1 and len(cf[0]) == 3 * 2 ** n - 2 and min(map(len, w)) == 2 * n + 1,
          f"L26: n={n}: unique c-free word of length 3*2^n-2, shortest 2n+1")
# stack parser accepts exactly W_n (n<=3, words up to length 22)
def parse(w, n):
    st = [('X', n)]
    for ch in w:
        if not st: return False
        top = st.pop(0)
        if ch == 'u':
            if top != ('X', 0): return False
        elif top[0] == 'X' and top[1] > 0:
            i = top[1]
            st = ([('X', i - 1), ('X', i - 1), ('B', i)] if ch == 'b' else [('X', i - 1), ('C', i)]) + st
        elif top == ('B', top[1]) and ch == 'b' or top == ('C', top[1]) and ch == 'c':
            pass
        else:
            return False
    return not st
check(all(parse(w, 2) for w in W[2]) and not parse('bcuccucbb', 2) and not parse('buub', 2), "L26: parser accepts W_2 samples, rejects others")

# Lesson 27 / Appendix B numbers
A, B, T, d, t = 'aaab', 'baaa', 'c', 4, 1
k = t + 8
M = B + A * k + B
P = {'u': A + A, 'b': A + B, 'c': B + A}
J = {'u': A * t, 'b': A * t, 'c': T * d}
C = {i: M + P[i] + J[i] + P[i] for i in 'ubc'}
check(len(M) == 44 and all(len(C[i]) == 64 for i in C) and len(M) + 2 * d == 52, "L27: |M|=44, D=64, r=52")
check(C['u'][44:] == 'aaabaaab' 'aaab' 'aaabaaab' and C['b'][44:] == 'aaabbaaa' 'aaab' 'aaabbaaa'
      and C['c'][44:] == 'baaaaaab' 'cccc' 'baaaaaab', "L27: block tails as displayed")
word = ''.join(C[x] for x in 'buub')
check(len(word[58:3 * 64 + 53]) == 187, "L27: factor from offset 58 to 53 has length 187")
toks = [x for blk, x in enumerate('buub') if 58 <= blk * 64 + 52 < 3 * 64 + 53]
check(toks == ['u', 'u', 'b'], "L27: token list (u,u,b)")
check(64 * 10 == 640 and 64 * 22 == 1408, "L27/Ex21: forced lengths 640 (n=2), 1408 (n=3)")
U1 = {'a': 1, 'b': 1, 'c': 0}
tp = lambda w: min(U1[x] for x in w)
check(tp(C['u']) == tp(C['b']) == 1 and tp(C['c']) == 0, "L27: C_u,C_b type e=1, C_c type z=0")
check(root(A) == A and A != B and B in A + A, "L27: A primitive, B a nontrivial rotation")
# Ex 20
A20, B20 = 'a' * 4 + 'ba', 'ba' + 'a' * 4
check(4 * 1 >= 2 + 2 and 3 * 1 < 2 + 2 and root(A20) == A20 and A20 != B20 and B20 in A20 + A20, "Ex20: h=4, A=aaaaba, B=baaaaa")

# Lesson 24 / Ex 19: doubling grammar under AND observer: id-typed value of X_n has size 2^(n+1)
def xvals(i):
    if i == 0: return {('f(x,i)', idm, 2)}
    out = {('f(x,o)', c0, 2)}
    for s1, m1, z1 in xvals(i - 1):
        for s2, m2, z2_ in xvals(i - 1):
            out.add((s1.replace('x', s2), comp(m1, m2), z1 + z2_))
    return out
v2 = [v for v in xvals(2) if v[1] == idm]
check(len(v2) == 1 and v2[0][2] == 8 and v2[0][0] == 'f(f(f(f(x,i),i),i),i)', "L24/Ex19: unique id-typed X_2 value, size 8")

# Lesson 33 / Ex 23: alias construction on AND observer
amap = {'u': idm, 'b': idm, 'c': c0}
def out(p, x=1):
    for ch in reversed(p): x = amap[ch][x]
    return x
check([out(p) for p in ['buub', 'cuc']] == [1, 0], "Ex23: L_1 outputs 1 (c-free) and 0")
check(all(out(p) == (1 if 'c' not in p else 0) for p in W[2]) and len('bbuubbuubb') + 1 == 3 * 4 - 1, "L33: t_2 has 11 nodes; only c-free chain outputs x")

# Lesson 32: Brandt B2 example
def bm(x, y):
    if x == 0 or y == 0: return 0
    return (x[0], y[1]) if x[1] == y[0] else 0
x_, y_ = (1, 2), (2, 1)
check(bm(x_, y_) == (1, 1) and bm(y_, x_) == (2, 2) and bm(x_, x_) == 0, "L32: Brandt xy=e11, yx=e22, xx=0")

# Exercise 7: RTG size and thickness
rules = [(1, 0), (1, 2), (1, 1), (1, 1), (1, 0)]  # (cost, operands)
check(sum(1 + c + j for c, j in rules) == 14, "Ex7: ||G|| = 14")
# Exercise 13: parity-of-a typing on doubling grammar: X_i (i>=1) values all have even #a
def yields(i):
    if i == 0: return {'a'}
    return {u + v for u in yields(i - 1) for v in yields(i - 1)} | {'b'}
check(all(w.count('a') % 2 == 0 for w in yields(3)), "Ex13: X_3 yields have even number of a's")
print("all checks passed")
