"""Classification of all 3^9 algebras {c0,c1,c2,f} with RELATIVE conjunctive contexts:
(Gamma, R, S): Gamma root-split 2-context with map f(v1 x, v2 y) or f(v2 y, v1 x) (v1,v2 translations),
S subset of B with |S|>=2 closed under Gamma, emptyset != R proper subset of S,
Gamma(p,p') in R  <=>  p,p' in R   for p,p' in S.   (Absolute contexts: Thm 5.18; relative: Thm 5.20.)
P-certificates: kappa_D finite, or a cost ranking.  Checks: no table is both E- and P-certified."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from exp_three_element import conj_context, tmonoid, canon
    from exp_kappa import kappa, deep_values
    from exp_ranking import has_ranking
B = (0, 1, 2)
SUBS = [frozenset(s) for k in (2, 3) for s in itertools.combinations(B, k)]
def rel_conj(tab):
    P = tmonoid(tab)
    for v1 in P:
        for v2 in P:
            for order in (0, 1):
                m = {(x, y): (tab[(v1[x], v2[y])] if order == 0 else tab[(v2[y], v1[x])]) for x in B for y in B}
                for S in SUBS:
                    if any(m[(x, y)] not in S for x in S for y in S): continue
                    for k in range(1, len(S)):
                        for R in itertools.combinations(sorted(S), k):
                            R = set(R)
                            if all((m[(x, y)] in R) == (x in R and y in R) for x in S for y in S):
                                return (v1, v2, order, sorted(S), sorted(R))
    return None
cnt = {'E_abs': 0, 'E_rel_only': 0, 'P_kappa': 0, 'P_rank_only': 0, 'residual': 0}
both = 0; resid = {}
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    ea = conj_context(tab) is not None
    er = ea or rel_conj(tab) is not None
    D = deep_values(tab)
    pk = kappa(tab, cap=100, base=D, alt=D)[0] != float('inf')
    pr = (not pk) and has_ranking(tab) is not None
    if er and (pk or pr): both += 1
    if ea: cnt['E_abs'] += 1
    elif er: cnt['E_rel_only'] += 1
    elif pk: cnt['P_kappa'] += 1
    elif pr: cnt['P_rank_only'] += 1
    else: cnt['residual'] += 1; resid.setdefault(canon(tab), vals)
print(cnt, '; tables certified both E and P (inconsistency):', both, '; residual orbits:', len(resid))
for v in resid.values(): print('   residual:', [list(v[0:3]), list(v[3:6]), list(v[6:9])])
json.dump({'counts': cnt, 'inconsistent': both, 'residual_orbits': [list(v) for v in resid.values()]},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element_rel.json'), 'w'), indent=1)
