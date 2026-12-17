"""Table-level classification of all 3^9 algebras Sigma={c0,c1,c2,f} (constants 0,1,2):
E-certified (conjunctive context, Thm 5.18), P-certified (kappa_D finite, Thm 3.x cancellation
criterion; includes affine and essentially unary), unresolved.  Consistency check: every
conjunctive table must have kappa_D infinite (else theorem or code is wrong)."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from exp_three_element import conj_context, affine_Z3, ess_unary, canon
    from exp_kappa import kappa, deep_values
B = (0, 1, 2)
cnt = {'E (conjunctive)': 0, 'P (kappa_D finite)': 0, 'unresolved': 0}
sub = {'affine': 0, 'ess_unary': 0}
kmax = 0; bad = 0; unres = {}
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    D = deep_values(tab)
    kd, _ = kappa(tab, cap=100, base=D, alt=D)
    if conj_context(tab):
        cnt['E (conjunctive)'] += 1
        if kd != float('inf'): bad += 1
        continue
    if kd != float('inf'):
        cnt['P (kappa_D finite)'] += 1; kmax = max(kmax, kd)
        if affine_Z3(tab): sub['affine'] += 1
        elif ess_unary(tab): sub['ess_unary'] += 1
    else:
        cnt['unresolved'] += 1; unres.setdefault(canon(tab), vals)
print(cnt, 'of which affine/ess.unary:', sub, '; max kappa_D among P:', kmax)
print('consistency: conjunctive tables with finite kappa_D:', bad)
print('unresolved orbits:', len(unres))
json.dump({'counts': cnt, 'sub': sub, 'kmax': kmax, 'inconsistent': bad,
           'unresolved_orbit_reps': [list(v) for v in unres.values()]},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element_full.json'), 'w'), indent=1)
