"""Finite arithmetic regression for the cyclic proof in Appendix A.
The symbolic calculation, not this enumeration, proves the bound.
"""
from math import gcd


def check():
    samples = shorter_distance = 0
    for D0 in range(1, 34):
        for E in range(1, 49):
            d = gcd(D0, E)
            for m in range(1, min(D0, E) + 1):
                g = D0 - m
                for L in range(E - m + 1):
                    F = E - m - L
                    p = max(0, (g - F + d - 1) // d)
                    k, sp = divmod(F + p*d - g, d)
                    assert p == 0 or k == 0
                    h = p*d + E - D0
                    assert h == k*d + L + sp >= 0
                    assert h % d == 0 and sp < d
                    # A few right lengths, including values below and above g.
                    for R in (0, max(0, g-1), g, g+d+1):
                        target = g + max(0, (R-g+d-1)//d)*d
                        s = target - R
                        ell = (R+s-g)//d
                        n = L+m+R
                        v = L+sp+D0+ell*d
                        assert v == n + sp + s and v % d == 0
                        assert n <= v < n + 3*D0
                        samples += 1
                        shorter_distance += E < D0
    assert shorter_distance > 0
    print(f"PASS: {samples:,} examples; {shorter_distance:,} with E < D0")


if __name__ == "__main__":
    check()
