"""Cost-ranking criterion for property P (constants for all elements, one binary symbol f).
rho: B -> {0,1,2}.  For every (q1,q2) with p=f(q1,q2) there must be a set J of jointly free
coordinates (f(q[J<-anything]) = p) such that among the coordinates outside J all have
rho < rho(p) except at most one with rho = rho(p)."""
import itertools, json, os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from exp_three_element import conj_context
B = (0, 1, 2)
def free_sets(tab, q):
    p = tab[q]; out = []
    for J in [(), (0,), (1,), (0, 1)]:
        ok = all(tab[tuple(z[J.index(i)] if i in J else q[i] for i in (0, 1))] == p
                 for z in itertools.product(B, repeat=len(J)))
        if ok: out.append(set(J))
    return out
def has_ranking(tab):
    for rho in itertools.product(B, repeat=3):
        good = True
        for q in itertools.product(B, repeat=2):
            p = tab[q]
            okq = False
            for J in free_sets(tab, q):
                rest = [i for i in (0, 1) if i not in J]
                hi = [i for i in rest if rho[q[i]] >= rho[p]]
                if len(hi) <= 1 and all(rho[q[i]] == rho[p] for i in hi):
                    okq = True; break
            if not okq: good = False; break
        if good: return rho
    return None
res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_three_element_full.json')))
unres = res['unresolved_orbit_reps']
ranked = [(v, has_ranking({(x, y): v[3 * x + y] for x in B for y in B})) for v in unres]
print('unresolved orbits:', len(unres), '; with a cost ranking:', sum(1 for _, r in ranked if r is not None))
for v, r in ranked:
    if r is None: print('   no ranking:', [v[0:3], v[3:6], v[6:9]])
# consistency over ALL tables: no conjunctive table may admit a ranking; count tables certified P by ranking
bad = 0; nrank = 0; nrank_tables_unres = 0
for vals in itertools.product(B, repeat=9):
    tab = {(x, y): vals[3 * x + y] for x in B for y in B}
    r = has_ranking(tab)
    if r is not None:
        nrank += 1
        if conj_context(tab): bad += 1
print('tables admitting a cost ranking:', nrank, '; of which conjunctive (inconsistency):', bad)
json.dump({'unresolved_with_ranking': [(v, r) for v, r in ranked], 'tables_with_ranking': nrank, 'inconsistent': bad},
          open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'exp_ranking.json'), 'w'), default=str)
