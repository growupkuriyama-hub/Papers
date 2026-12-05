"""E5 — converse (role-swap) symmetry for conservativity, Omega_4 layer (a,b,c); d ignored (EXT).
Bayesian learner, uniform prior over H4 = 1- and 2-literal conjunctions/disjunctions of atoms
{x>=1, x==0, x>=y : x,y in {a,b,c}}.  H4 is closed under the swap b<->c.
Targets: not-all = b>=1 (conservative), not-only = c>=1 (its converse; non-conservative).
Two scene priors: 'sym' (a,b,c iid uniform 0..4) and 'cmp26' (our reconstruction of the 2026
CON items: a>=1 always, a+b<=4, c<=4).  Posterior-predictive (Bayes-mean) accuracy on fresh scenes
after k labelled examples, averaged over N_MC runs.  Pre-registered in 09 (H5)."""
import json, sys, itertools
import numpy as np

VARS = {"a": 0, "b": 1, "c": 2}
def atoms():
    A = []
    for x in VARS:
        A.append((f"{x}>=1", lambda s, i=VARS[x]: s[:, i] >= 1))
        A.append((f"{x}==0", lambda s, i=VARS[x]: s[:, i] == 0))
    for x, y in itertools.permutations(VARS, 2):
        A.append((f"{x}>={y}", lambda s, i=VARS[x], j=VARS[y]: s[:, i] >= s[:, j]))
    return A

def hypotheses():
    A = atoms(); H = [(n, f) for n, f in A]
    for (n1, f1), (n2, f2) in itertools.combinations(A, 2):
        H.append((f"({n1})&({n2})", lambda s, f1=f1, f2=f2: f1(s) & f2(s)))
        H.append((f"({n1})|({n2})", lambda s, f1=f1, f2=f2: f1(s) | f2(s)))
    return H

def sample(kind, m, rng):
    if kind == "sym":
        return rng.integers(0, 5, size=(m, 3))
    if kind == "cmp26":
        out = np.zeros((m, 3), dtype=int)
        a = rng.integers(1, 5, size=m); b = np.array([rng.integers(0, 5 - x) for x in a]); c = rng.integers(0, 5, size=m)
        out[:, 0], out[:, 1], out[:, 2] = a, b, c
        return out
    raise ValueError(kind)

def run(kind, target, K=20, NMC=4000, seed=20261205):
    rng = np.random.default_rng(seed)
    H = hypotheses()
    tgt = {"not-all": lambda s: s[:, 1] >= 1, "not-only": lambda s: s[:, 2] >= 1}[target]
    acc = np.zeros(K + 1)
    test = sample(kind, 2000, rng)
    Htest = np.array([h(test) for _, h in H])            # |H| x 2000
    ytest = tgt(test)
    for _ in range(NMC):
        tr = sample(kind, K, rng); ytr = tgt(tr)
        Htr = np.array([h(tr) for _, h in H])           # |H| x K
        consistent = np.ones(len(H), dtype=bool)
        for k in range(K + 1):
            if k > 0:
                consistent &= (Htr[:, k - 1] == ytr[k - 1])
            # exact integer majority (bug fix after first run: float ties at exactly 1/2 broke symmetry)
            votes = consistent.astype(np.int64) @ Htest.astype(np.int64)
            pred = 2 * votes >= consistent.sum()
            acc[k] += (pred == ytest).mean()
    return (acc / NMC).round(4).tolist()

if __name__ == "__main__":
    out = {}
    for kind in ("sym", "cmp26"):
        for tgt in ("not-all", "not-only"):
            out[f"{kind}|{tgt}"] = run(kind, tgt, NMC=int(sys.argv[2]) if len(sys.argv) > 2 else 4000)
            print(kind, tgt, out[f"{kind}|{tgt}"][:9], flush=True)
    json.dump(out, open(sys.argv[1], "w"), indent=1)
