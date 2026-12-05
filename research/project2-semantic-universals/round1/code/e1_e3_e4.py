"""E1 (row-pattern enumeration), E3 (extrapolation horizon for recognizable quantifiers),
E4 (text-learning tell-tale sanity checks).  All exact / finite.  Pre-registered in 09."""
import json, sys, itertools, random
from collections import Counter

def sw(row):
    return sum(1 for i in range(len(row) - 1) if row[i] != row[i + 1])

def is_up(row):   # final segment of 1s
    return all(row[i] <= row[i + 1] for i in range(len(row) - 1))
def is_down(row):
    return all(row[i] >= row[i + 1] for i in range(len(row) - 1))
def is_conv(row): # 0*1*0*
    ones = [i for i, x in enumerate(row) if x]
    return not ones or all(row[i] for i in range(ones[0], ones[-1] + 1))

def e1(nmax=14):
    out = {}
    for n in range(0, nmax + 1):
        L = n + 1
        c = Counter(); swd = Counter()
        for bits in itertools.product((0, 1), repeat=L):
            const = len(set(bits)) == 1
            up, dn, cv = is_up(bits), is_down(bits), is_conv(bits)
            c["all"] += 1; c["nonconst"] += (not const)
            c["up"] += up; c["down"] += dn; c["conv"] += cv
            c["up_nonconst"] += up and not const; c["down_nonconst"] += dn and not const
            c["conv_nonconst"] += cv and not const
            c["nonconvex"] += (not cv)
            swd[sw(bits)] += 1
        out[n] = {"counts": dict(c), "switch_distribution": dict(sorted(swd.items()))}
    return out

# ---------- E3 ----------
def nu(x, t, p):
    return x if x < t + p else t + ((x - t) % p)

def e3(R=40):
    res = {}
    for (t, p) in [(0, 1), (1, 1), (0, 2), (1, 2), (2, 1)]:
        m = t + p
        cells = [(i, j) for i in range(m) for j in range(m)]
        quants = []
        for mask in range(1 << len(cells)):
            F = {cells[k] for k in range(len(cells)) if mask >> k & 1}
            quants.append(F)
        def val(F, a, b): return (nu(a, t, p), nu(b, t, p)) in F
        # (i) box determines: trivial by construction; check that distinct F give distinct sets on [0,R)^2
        sigs = {}
        ok_box = True
        for F in quants:
            sig = tuple(val(F, a, b) for a in range(R) for b in range(R))
            if sig in sigs: ok_box = False
            sigs[sig] = 1
        # (ii) minimal size horizon N: agreement on all a+b<=N implies equality
        def first_diff(F, G):
            for s in range(0, 2 * R):
                for a in range(0, s + 1):
                    b = s - a
                    if a < R and b < R and val(F, a, b) != val(G, a, b): return s
            return None
        worst = -1
        for F, G in itertools.combinations(quants, 2):
            d = first_diff(F, G)
            if d is not None: worst = max(worst, d)
        # monotone (right-up) members on rows up to 2R and their worst horizon
        def is_mon(F):
            for nn in range(0, 2 * R):
                row = [val(F, a, nn - a) for a in range(0, nn + 1) if a < R and nn - a < R]
                if any(row[i] and not row[i + 1] for i in range(len(row) - 1)): return False
            return True
        mons = [F for F in quants if is_mon(F)]
        worst_mon = -1
        for F, G in itertools.combinations(mons, 2):
            d = first_diff(F, G)
            if d is not None: worst_mon = max(worst_mon, d)
        res[f"t={t},p={p}"] = {"n_quantifiers": len(quants), "distinct_on_box_implies_distinct": ok_box,
                               "worst_first_difference_size": worst, "bound_2(t+p)-2": 2 * m - 2,
                               "n_monotone": len(mons), "worst_first_difference_size_monotone": worst_mon}
    # explicit: monotone pair with large horizon, non-monotone pair with small horizon
    K = 25
    atleast = lambda a, b: a >= K
    atleast_plus = lambda a, b: a >= K + 1
    d1 = min(a + b for a in range(60) for b in range(60) if atleast(a, b) != atleast_plus(a, b))
    even = lambda a, b: a % 2 == 0
    odd = lambda a, b: a % 2 == 1
    d2 = min(a + b for a in range(60) for b in range(60) if even(a, b) != odd(a, b))
    res["explicit"] = {f"at least {K} vs at least {K+1} (both MON, FO)": d1, "even vs odd (both non-MON)": d2}
    return res

# ---------- E4 ----------
def e4(rows=30, trials=200, seed=20261205):
    rng = random.Random(seed)
    most = {(a, n - a) for n in range(rows + 1) for a in range(n + 1) if a > n - a}
    def smooth_on_trunc(S):
        for (a, b) in S:
            if a + b + 1 <= rows and (a + 1, b) not in S: return False
            if b >= 1 and (a, b - 1) not in S: return False
        return True
    ok = 0
    for _ in range(trials):
        # harness fix (post first run, see 10): sample T from rows <= 20 so that a fresh row exists
        T = set(rng.sample(sorted(x for x in most if sum(x) <= 20), 5))
        n0 = max(a + b for a, b in T) + 1
        if n0 % 2 == 0: n0 += 1  # pick an odd row so that (n0+1)/2 , (n0-1)/2 is the boundary point
        if n0 > rows: continue
        corner = ((n0 + 1) // 2, (n0 - 1) // 2)
        Qp = most - {corner}
        ok += (T <= Qp) and (Qp < most) and smooth_on_trunc(Qp)
    # persistent sets: Dickson basis tell-tale
    ok2 = 0
    for _ in range(trials):
        gens = [(rng.randrange(8), rng.randrange(8)) for _ in range(rng.randrange(1, 5))]
        U = {(a, b) for a in range(rows) for b in range(rows) if any(a >= x and b >= y for x, y in gens)}
        basis = {g for g in U if not any((h != g and h[0] <= g[0] and h[1] <= g[1]) for h in U)}
        # learner = up-closure of basis; equals U on truncation
        V = {(a, b) for a in range(rows) for b in range(rows) if any(a >= x and b >= y for x, y in basis)}
        ok2 += (V == U)
    # 'some' in the smooth class: Q' = {a>=2} ∪ {(1,b): b < b0}
    some = {(a, b) for a in range(rows) for b in range(rows) if a >= 1}
    ok3 = 0
    for _ in range(trials):
        T = set(rng.sample(sorted(x for x in some if x[1] <= 20), 5)); b0 = max(b for _, b in T) + 1
        Qp = {(a, b) for (a, b) in some if a >= 2 or b < b0}
        def smooth_box(S):
            for (a, b) in S:
                if a + 1 < rows and (a + 1, b) not in S: return False
                if b >= 1 and (a, b - 1) not in S: return False
            return True
        ok3 += (T <= Qp) and (Qp < some) and smooth_box(Qp)
    return {"most_no_telltale_constructions_ok": f"{ok}/{trials}", "persistent_basis_learner_ok": f"{ok2}/{trials}",
            "some_no_telltale_in_smooth_class_ok": f"{ok3}/{trials}"}

if __name__ == "__main__":
    out = {"E1": e1(), "E3": e3(), "E4": e4()}
    json.dump(out, open(sys.argv[1], "w"), indent=1)
    for n in (2, 4, 8, 14):
        print("E1 n=", n, out["E1"][n]["counts"])
    print("E3", json.dumps(out["E3"], indent=1))
    print("E4", out["E4"])
