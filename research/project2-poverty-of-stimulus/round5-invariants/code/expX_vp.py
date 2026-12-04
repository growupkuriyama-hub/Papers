"""EXPLORATORY (after expX): Y-hat (2-local of DECL predicate fillers, cap counter) versus L(VP) (number-neutral)."""
import random
from functools import lru_cache
from grammar import TARGET_W, make_np_recognizer, PRED
from expA_invariants import sample, first_positive
from expX_xhat import local_model, xhat_strings

rec_np, _ = make_np_recognizer(False)
AGRS = ('is', 'are', 'can')

def rec_vp(toks):
    toks = tuple(toks)
    @lru_cache(maxsize=None)
    def vp(i, j):
        if j - i == 1 and toks[i] in PRED: return True
        if j - i >= 3 and toks[i] == 'see' and rec_np(list(toks[i+1:j])): return True
        if j - i >= 6 and toks[i] == 'think' and toks[i+1] == 'that':
            for k in range(i + 4, j - 1):
                if toks[k] in AGRS and rec_np(list(toks[i+2:k])) and vp(k + 1, j): return True
        return False
    return vp(0, len(toks))

for depth in (1, 2, 3):
    train = sample(300, depth, random.Random(20261204))
    ys = []
    for t, _ in train:
        j = first_positive(t, TARGET_W)
        if t[0] == 'the' and t[-1] == '.':
            ys.append(tuple(t[j + 1:-1]))
    B, S, E = local_model(ys)
    xs = xhat_strings(B, S, E, TARGET_W, 11)
    bad = [u for u in xs if not rec_vp(u)]
    print(f"depth<={depth}: {len(ys)} predicate fillers, {len(B)} bigrams; Y-hat strings len<=11: {len(xs)}; not in L(VP): {len(bad)}")
    for u in sorted(bad, key=len)[:5]:
        print("   counterexample:", ' '.join(u))

# k = 3 (trigram) version, EXPLORATORY
def local3(fills):
    T, S, E = set(), set(), set()
    for f in fills:
        g = ('<s>',) + f + ('</s>',)
        T.update(zip(g, g[1:], g[2:]))
    return T

def in3(u, T, w):
    g = ('<s>',) + u + ('</s>',)
    if any(t not in T for t in zip(g, g[1:], g[2:])): return False
    s = 0
    for x in u:
        s += w.get(x, 0)
        if s > 0: return False
    return s == 0

def enum3(T, w, maxlen):
    succ = {}
    for a, b, c in T: succ.setdefault((a, b), set()).add(c)
    out = []
    def dfs(seq, s):
        if s > 0: return
        key = (seq[-2] if len(seq) > 1 else '<s>', seq[-1])
        if s == 0 and '</s>' in succ.get(key, ()): out.append(tuple(seq))
        if len(seq) >= maxlen: return
        for c in sorted(succ.get(key, ())):
            if c != '</s>': dfs(seq + [c], s + w.get(c, 0))
    for (a, b) in [k for k in succ if k[0] == '<s>']:
        dfs([b], w.get(b, 0))
    return out

print("\n-- trigram (k=3) versions")
for depth in (2, 3):
    train = sample(300, depth, random.Random(20261204))
    ys, xs_f = [], []
    for t, _ in train:
        j = first_positive(t, TARGET_W)
        if t[0] == 'the' and t[-1] == '.':
            ys.append(tuple(t[j + 1:-1])); xs_f.append(tuple(t[:j]))
        elif t[0] in ('I', 'there'):
            xs_f.append(tuple(t[j + 1:-1]))
    for name, fills, rec in (('NP', xs_f, lambda u: rec_np(list(u))), ('VP', ys, rec_vp)):
        T = local3(fills)
        strs = enum3(T, TARGET_W, 11)
        bad = [u for u in strs if not rec(u)]
        print(f"depth<={depth} {name}: {len(T)} trigrams; strings len<=11: {len(strs)}; not in L({name}): {len(bad)}  {[' '.join(u) for u in sorted(bad, key=len)[:3]]}")

# EXPLORATORY: two context-typed counters (weights on local contexts) instead of one additive counter.
NOMEND = None
def typed_ok(u):
    nounish = lambda x: x in ('key', 'keys', 'boy', 'boys', 'here', 'red', 'saw')
    c_rel = c_comp = 0
    for i, x in enumerate(u):
        prev = u[i - 1] if i else '<s>'
        nxt = u[i + 1] if i + 1 < len(u) else '</s>'
        if x == 'that' and nounish(prev) and nxt == 'the':
            c_rel -= 1
        elif x == 'that' and prev == 'think':
            c_comp -= 1
        elif x == 'saw':
            c_rel += 1
        elif x in ('is', 'are', 'can') and prev != 'that':
            c_comp += 1
        if c_rel > 0 or c_comp > 0:
            return False
    return c_rel == 0 and c_comp == 0

print("\n-- trigram-local cap two typed counters (relative: N/Pred/saw + that + the ... saw; complement: think that ... Agr)")
for depth in (2, 3):
    train = sample(300, depth, random.Random(20261204))
    ys, xs_f = [], []
    for t, _ in train:
        j = first_positive(t, TARGET_W)
        if t[0] == 'the' and t[-1] == '.':
            ys.append(tuple(t[j + 1:-1])); xs_f.append(tuple(t[:j]))
        elif t[0] in ('I', 'there'):
            xs_f.append(tuple(t[j + 1:-1]))
    for name, fills, rec in (('NP', xs_f, lambda u: rec_np(list(u))), ('VP', ys, rec_vp)):
        T = local3(fills)
        strs = [u for u in enum3(T, TARGET_W, 12) if typed_ok(u)]
        bad = [u for u in strs if not rec(u)]
        miss = sum(1 for f in fills if not (in3(f, T, TARGET_W) and typed_ok(f)))
        print(f"depth<={depth} {name}: strings len<=12 passing: {len(strs)}; not in L({name}): {len(bad)} {[' '.join(u) for u in sorted(bad, key=len)[:3]]}; training fillers rejected: {miss}")
