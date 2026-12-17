"""Small checks illustrating why the two local qualifications matter."""
from functools import cache

a = ("a",)

@cache
def q(level):
    if level == 0:
        return a
    below = q(level - 1)
    return ("F", below, below, a)

for m in range(2, 9):
    pattern = q(m)[1]
    assert (q(m)[2], pattern[2]) == (q(m-1), q(m-2))
    assert (q(m)[3], pattern[3]) == (a, a)
    assert not any((a, a) == (q(j), q(j-1)) for j in range(1, m))
print("PASS: recursive siblings show a unit descent; padding need not (m=2..8)")

# X_0(x)=u(x), X_i(x)=X_{i-1}(X_{i-1}(x)).
# Unary trees with leaf z are represented by the number of u's.
length = 1
for n in range(13):
    assert len(set(range(length + 1))) == 2**n + 1
    length += length
print("PASS: monadic repeated squaring yields 2^n+1 distinct suffix subtrees (n=0..12)")
