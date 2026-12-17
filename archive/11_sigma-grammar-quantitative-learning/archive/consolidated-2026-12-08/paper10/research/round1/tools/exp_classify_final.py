"""Final table-level classification of all 3^9 observers on Sigma_3 with all certificates.
E: absolute or relative conjunctive context.  P: kappa_D, cost ranking, hierarchical (layered)
cancellation, congruence criterion.  Consistency: no E table may carry any P certificate."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from exp_three_element import conj_context
    from exp_three_element_rel import rel_conj
    from exp_kappa import kappa, deep_values
    from exp_ranking import has_ranking
    from exp_hier import hier_certificate
    from exp_congruence import congruence_certificate
B = (0, 1, 2)
import random
random.seed(20261205)
cnt = {}; incons = 0; uncert = 0; sampled = 0
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    E = 'E_abs' if conj_context(tab) else ('E_rel' if rel_conj(tab) else None)
    if E and random.random() > 600 / 18606:
        cnt[E] = cnt.get(E, 0) + 1; continue
    if E: sampled += 1
    D = deep_values(tab)
    Pc = None
    if kappa(tab, cap=100, base=D, alt=D)[0] != float('inf'): Pc = 'P_kappaD'
    elif has_ranking(tab): Pc = 'P_rank'
    elif hier_certificate(tab): Pc = 'P_hier'
    elif congruence_certificate(tab): Pc = 'P_cong'
    if E and Pc: incons += 1
    key = E or Pc or 'UNCERTIFIED'
    if key == 'UNCERTIFIED': uncert += 1
    cnt[key] = cnt.get(key, 0) + 1
print(cnt); print('E tables fully checked for P certificates:', sampled, '; of these carrying a P certificate (inconsistency):', incons, '; uncertified tables:', uncert)
json.dump({'counts': cnt, 'inconsistent': incons, 'uncertified': uncert, 'E_sampled_for_consistency': sampled},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_classify_final.json'), 'w'), indent=1)
