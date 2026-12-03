"""Check of Theorem N1 (rigidity of D_1) on a finite range.
For every pair of distinct bicyclic elements x=(i,j), y=(i',j') with
0<=i,j,i',j'<=R we take representative words b^i a^j and build
  if j != j': p = x b^N y, q = y b^N x
  else      : p = x a^N y, q = y a^N x      (N = R+1)
and verify: p, q nonempty, bicyclic images distinct, and p, q share an
explicit context (a^m, b^n) in D_1 (both completions are Dyck words).
Distinct images give distinct distributions because the bicyclic monoid is
the syntactic monoid of D_1 [KNOWN]. So p, q conflict."""
from hier_lib import bic_of, in_dyck
R = 6; N = R + 1
bad = 0; cnt = 0
for i in range(R + 1):
    for j in range(R + 1):
        for i2 in range(R + 1):
            for j2 in range(R + 1):
                if (i, j) == (i2, j2): continue
                x = "b" * i + "a" * j; y = "b" * i2 + "a" * j2
                z = ("b" if j != j2 else "a") * N
                p, q = x + z + y, y + z + x
                P, Q = bic_of(p), bic_of(q)
                m = max(P[0], Q[0])
                ok = (P != Q and P[1] - P[0] == Q[1] - Q[0]
                      and in_dyck("a" * m + p + "b" * (m - P[0] + P[1]))
                      and in_dyck("a" * m + q + "b" * (m - Q[0] + Q[1])))
                cnt += 1
                if not ok:
                    bad += 1; print("FAIL", (i, j), (i2, j2), P, Q)
print(f"pairs checked: {cnt}, failures: {bad}")
