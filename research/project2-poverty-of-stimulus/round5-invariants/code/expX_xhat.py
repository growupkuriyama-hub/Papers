"""Experiment X (11_EXPERIMENTS.md 0.5): X-hat = 2-local language of extracted fillers intersected with the
counter conditions (sum 0, all prefix sums <= 0), versus L(NP) (evaluator recogniser).
Fillers are extracted from training sentences with the weight w (w* here: C5-type input for this check;
the learned-w version is in expB)."""
import random
import sys
from collections import Counter
from grammar import TARGET_W, make_np_recognizer, gen_sentence, is_diagnostic
from expA_invariants import sample, first_positive

SEED = 20261204


def extract_fillers(train, w):
    """DECL: t[:j]; OBJ/EXIST: t[j+1:-1]; Q: not used (subject/VP split unknown)."""
    out = []
    for t, _ in train:
        j = first_positive(t, w)
        if j is None:
            continue
        if t[0] == 'the':
            out.append(tuple(t[:j]))
        elif t[0] in ('I', 'there'):
            out.append(tuple(t[j + 1:-1]))
    return out


def local_model(fillers):
    B, S, E = set(), set(), set()
    for f in fillers:
        S.add(f[0]); E.add(f[-1])
        B.update(zip(f, f[1:]))
    return B, S, E


def xhat_strings(B, S, E, w, maxlen):
    succ = {}
    for a, b in B:
        succ.setdefault(a, set()).add(b)
    out = []
    def dfs(seq, s):
        if s > 0:
            return
        if seq[-1] in E and s == 0:
            out.append(tuple(seq))
        if len(seq) >= maxlen:
            return
        for b in sorted(succ.get(seq[-1], ())):
            dfs(seq + [b], s + w.get(b, 0))
    for a in sorted(S):
        dfs([a], w.get(a, 0))
    return out


def in_xhat(u, B, S, E, w):
    if not u or u[0] not in S or u[-1] not in E:
        return False
    if any((a, b) not in B for a, b in zip(u, u[1:])):
        return False
    s = 0
    for x in u:
        s += w.get(x, 0)
        if s > 0:
            return False
    return s == 0


def main(depth=2, maxlen=11):
    rng = random.Random(SEED)
    train = sample(300, depth, rng)
    w = TARGET_W
    fillers = extract_fillers(train, w)
    B, S, E = local_model(fillers)
    rec_neutral, _ = make_np_recognizer(False)
    rec_aware, _ = make_np_recognizer(True)
    print(f"training depth <= {depth}: {len(fillers)} fillers, {len(B)} bigrams, starts {sorted(S)}, ends {sorted(E)}")
    xs = xhat_strings(B, S, E, w, maxlen)
    bad_neutral = [u for u in xs if not rec_neutral(u)]
    bad_aware = [u for u in xs if not rec_aware(u)]
    print(f"X-hat strings of length <= {maxlen}: {len(xs)}; not in L(NP) ignoring number: {len(bad_neutral)}; not in L(NP) with number agreement: {len(bad_aware)}")
    for u in sorted(bad_neutral, key=len)[:8]:
        print("   neutral counterexample:", ' '.join(u))
    for u in sorted(bad_aware, key=len)[:4]:
        print("   agreement counterexample:", ' '.join(u))
    # completeness: random deep NPs (unseen depth) must be in X-hat
    miss = 0
    tot = 0
    for _ in range(3000):
        t, info = gen_sentence('OBJ', 4, random.Random(rng.random()))
        u = tuple(t[2:-1])
        if len(u) > 40:
            continue
        tot += 1
        if not in_xhat(u, B, S, E, w):
            miss += 1
    print(f"completeness on {tot} random NPs of depth <= 4: missing from X-hat {miss}")
    # H and L fillers
    for f in ('the boy that is red', 'the boy that red can', 'the keys that is red'):
        print(f"   '{f}': in X-hat {in_xhat(tuple(f.split()), B, S, E, w)}, in L(NP) neutral {rec_neutral(f.split())}, aware {rec_aware(f.split())}")
    missing_bigrams = set()
    # which bigrams of L(NP) are absent from B?  (generate many NPs)
    allB = set()
    for _ in range(20000):
        t, _ = gen_sentence('OBJ', 4, random.Random(rng.random()))
        allB.update(zip(t[2:-1], t[3:-1]))
    print(f"   bigrams of L(NP) seen in 20000 deep NPs: {len(allB)}; absent from training B: {len(allB - B)}  {sorted(allB - B)[:10]}")


if __name__ == '__main__':
    for d in (1, 2):
        main(depth=d)
        sys.stdout.flush()
