"""Finite checks for the start-to-start cut and its earlier guarded core."""
from itertools import product

cases = 0
for m in range(1, 6):
    for ds in product(range(1, 7), repeat=m+1):
        # The minimum distance may be attained only outside this batch.
        for p in range(1, min(ds)+1):
            for width in range(1, p+1):
                a, z = 'abc', 'xy'
                w = z + a*(p-width)
                literal = a*ds[0] + ''.join(z+a*(d-width) for d in ds[1:])
                core = a*p+w+''.join(a*(d-p)+w for d in ds[1:-1])
                assert literal == a*(ds[0]-p)+core+a*(ds[-1]-p)
                assert len(a)*sum(ds)-len(literal) == m*(len(a)*width-len(z))
                # Check the two permitted word swaps and the residual budget.
                u = ds[0]
                for j,d in enumerate(ds[1:],1):
                    assert u >= p
                    left = a*u+w*j+a*(d-p)
                    middle = a*(u-p)+w*j+a*d
                    right = a*(u-p+d)+w*j
                    assert len(left) == len(middle) == len(right)
                    assert left == a*(u-p)+a*p+w*j+a*(d-p)
                    assert middle == a*(u-p)+w*j+a*p+a*(d-p)
                    u += d-p
                assert u == sum(ds)-m*p and 0 <= u < sum(ds)
                assert len(a*u+w*m) == len(literal)
                cases += 1
print('start-to-start batches, old cores and cut offsets:', cases)
