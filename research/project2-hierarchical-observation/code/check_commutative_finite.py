"""Check of Theorem N2 pairs (commutative x finite observers fail).
D_1 : x = a^M b^N a^N,          y = a^(M+p) b^N a^(N-p)
L_if: x = a^M (pc)^N a^N,       y = a^(M+p) (pc)^N a^(N-p)
with 0<=M, p>=1, M+p<N. Same Parikh vector; for any finite s with index<=M,
N-p and period dividing p they have equal s-value (argument in 04).
Here we verify they CONFLICT: a shared context and a separating context."""
from hier_lib import in_dyck, in_ifthen, bic_of
bad = 0; cnt = 0
for M in range(0, 5):
    for p in range(1, 4):
        for N in range(M + p + 1, M + p + 4):
            # D_1
            x = "a"*M + "b"*N + "a"*N; y = "a"*(M+p) + "b"*N + "a"*(N-p)
            j = N  # left a^j with j >= debt
            sh = in_dyck("a"*j + x + "b"*(j-(N-M)+N)) and in_dyck("a"*j + y + "b"*(j-(N-M)+N))
            jj = N - M - p  # exactly y's debt: x underflows
            sep = in_dyck("a"*jj + y + "b"*(jj-(N-M-p)+N-p)) and not in_dyck("a"*jj + x + "b"*(jj-(N-M-p)+N-p))
            # L_if (a=if, c=then)
            X = "a"*M + "pc"*N + "a"*N; Y = "a"*(M+p) + "pc"*N + "a"*(N-p)
            sh2 = in_ifthen("a"*j + X + "pc"*(j-(N-M)+N) + "p") and in_ifthen("a"*j + Y + "pc"*(j-(N-M)+N) + "p")
            sep2 = in_ifthen("a"*jj + Y + "pc"*(jj-(N-M-p)+N-p) + "p") and not in_ifthen("a"*jj + X + "pc"*(jj-(N-M-p)+N-p) + "p")
            par = sorted(x) == sorted(y) and sorted(X) == sorted(Y)
            cnt += 1
            if not (sh and sep and sh2 and sep2 and par):
                bad += 1; print("FAIL", M, p, N, sh, sep, sh2, sep2, par)
print(f"cases: {cnt}, failures: {bad}")
