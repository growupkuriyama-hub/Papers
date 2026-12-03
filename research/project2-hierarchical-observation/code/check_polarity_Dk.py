"""EXPERIMENT ONLY for Theorem N3 / P2 on D_2 = Dyck over () [].
(1) Untyped height observer h (opens push, closes pop, bracket kind ignored):
    for all factors x,y of length <= Lf, search contexts (u,v) with |u|,|v|<=Lc;
    report any pair with h(x)=h(y), a shared context found, and different
    reduced forms (= different distributions). Expect none.
    Limitation: a bounded search can miss shared contexts; but the claim
    'no conflict' is proved in 05 and this only looks for counterexamples.
(2) Inverted polarity for the pair x=c^N o^N, y=c^(N+p) o^(N+p): conflict."""
import itertools
from hier_lib import dyck_reduce, in_dyck, bic_of
A = "()[]"; Lf = 5; Lc = 5
words = [""] + ["".join(t) for n in range(1, Lc+1) for t in itertools.product(A, repeat=n)]
# contexts: keep only u that are prefixes of Dyck words and v suffixes (else no completion)
def h(w): return bic_of(w, call="([", ret=")]")
factors = ["".join(t) for n in range(1, Lf+1) for t in itertools.product(A, repeat=n)]
ctx_of = {}
U = [u for u in words if dyck_reduce(u) is not None and dyck_reduce(u)[0] == ""]
V = [v for v in words if dyck_reduce(v) is not None and dyck_reduce(v)[1] == ""]
for x in factors:
    r = dyck_reduce(x)
    if r is None: ctx_of[x] = frozenset(); continue
    ctx_of[x] = frozenset((u, v) for u in U for v in V if in_dyck(u + x + v))
by_h = {}
for x in factors: by_h.setdefault(h(x), []).append(x)
viol = 0
for t, xs in by_h.items():
    for x, y in itertools.combinations(xs, 2):
        if ctx_of[x] & ctx_of[y] and dyck_reduce(x) != dyck_reduce(y):
            viol += 1
            if viol < 5: print("VIOLATION", x, y)
print(f"(1) factors<= {Lf}, contexts<= {Lc}: violations = {viol}")
bad = 0
for N in range(1, 5):
    for p in range(1, 4):
        x = ")"*N + "("*N; y = ")"*(N+p) + "("*(N+p)
        inv = lambda w: bic_of(w, call=")", ret="(")
        share = in_dyck("("*(N+p) + x + ")"*(N+p)) and in_dyck("("*(N+p) + y + ")"*(N+p))
        sep = in_dyck("("*N + x + ")"*N) and not in_dyck("("*N + y + ")"*N)
        if not (share and sep and inv(x) == inv(y) == (0, 0)): bad += 1
print(f"(2) inverted-polarity pairs failing the check: {bad}")
