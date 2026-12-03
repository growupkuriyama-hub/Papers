"""Check N(h,k) <= h*(R*h)**k for the recurrence of 06 Prop. B1:
N(h,0)=h, N(0,k)=0, N(h,k)=1+N(h-1,k)+(R-1)*N(h-1,k-1)."""
from functools import lru_cache
ok = True
for R in range(1, 7):
    @lru_cache(maxsize=None)
    def N(h, k):
        if h <= 0: return 0
        if k == 0: return h
        return 1 + N(h - 1, k) + (R - 1) * N(h - 1, k - 1)
    for h in range(0, 60):
        for k in range(0, 8):
            if N(h, k) > h * (R * h) ** k:
                ok = False; print("violation", R, h, k, N(h, k))
print("bound holds for R<=6, h<60, k<8" if ok else "bound FAILS")
