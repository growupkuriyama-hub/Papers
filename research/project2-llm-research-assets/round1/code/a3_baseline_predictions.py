#!/usr/bin/env python3
"""Pre-registration baselines for the POS experiment.
Contrast per (row, order): Delta = mean lp(H^c) - mean lp(U \\ H^c), U = 11 unseen valid words,
H^c = 4 unseen words violating the protected Horn inequality of the row's crossing placement
(for row 10/13 these are the abstract words outside {x0<=x1} / {x1<=x2}).
D = mean_{crossing orders} Delta - mean_{noncrossing orders} Delta.  06 predicts D<0 (reach indicator).
Baselines: add-alpha n-gram LMs on the 10-token words, position-unigram (independent slots).
Also exports the abstract-coordinate bookkeeping used by the analysis."""
import sys, json, math, itertools
sys.path.insert(0,'.')
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample, laminar_reach, permute_vec, R
from pos_lm import word_ids, bits, V
def ngram_lp(sample, n, alpha):
    cnt={}; ctxc={}
    for v in sample:
        w=word_ids(bits(v),bits(v))
        for i in range(1,len(w)):
            c=tuple(w[max(0,i-n+1):i]); cnt[(c,w[i])]=cnt.get((c,w[i]),0)+1; ctxc[c]=ctxc.get(c,0)+1
    out=[]
    for v in range(16):
        w=word_ids(bits(v),bits(v)); lp=0
        for i in range(1,len(w)):
            c=tuple(w[max(0,i-n+1):i]); lp+=math.log((cnt.get((c,w[i]),0)+alpha)/(ctxc.get(c,0)+alpha*V))
        out.append(lp)
    return out
# abstract protected sets (row 10: x0<=x1 ; row 13: x1<=x2), abstract coordinates = bits of PAPER_ROWS vectors
def horn_violating_abstract(row):
    # paper coordinate x_i = script bit (3-i) (verified against laminar_reach at identity order)
    p,q = (3,2) if row==10 else (2,1)   # row10: x0<=x1 ; row13: x1<=x2
    return {v for v in range(16) if ((v>>p)&1)==1 and ((v>>q)&1)==0}
def physical_of(v_abs, perm): return permute_vec(v_abs, perm)
def main():
    res={}
    for row in (10,13):
        viol_abs=horn_violating_abstract(row)
        per={}
        for p in PERMS:
            s=transform_sample(PAPER_ROWS[row-1],p); lam=laminar_reach(s)
            unseen=[v for v in range(16) if v not in s]
            viol=[physical_of(a,p) for a in viol_abs]; assert all(x in unseen for x in viol)
            crossing = len(lam)==12
            if crossing: assert set(lam)==set(unseen+list(s))-set(viol)
            rest=[v for v in unseen if v not in viol]
            d={'crossing':crossing}
            for name,lp in [('uni',None),('bi',ngram_lp(s,2,0.1)),('tri',ngram_lp(s,3,0.1)),('bi_a1',ngram_lp(s,2,1.0))]:
                if name=='uni':
                    # position-unigram over slots: p(x_j=1)=freq, smoothed add-0.1; full word lp (b-half deterministic copy)
                    lp=[]
                    for v in range(16):
                        t=0
                        for j in range(R):
                            f=sum((u>>j)&1 for u in s); pr=(f+0.1)/(len(s)+0.2)
                            t+=math.log(pr if (v>>j)&1 else 1-pr)
                        lp.append(t)
                d[name]=sum(lp[v] for v in viol)/4 - sum(lp[v] for v in rest)/len(rest)
            d['laminar']= -1.0 if crossing else 0.0
            per[''.join(map(str,p))]=d
        D={k: sum(d[k] for d in per.values() if d['crossing'])/8 - sum(d[k] for d in per.values() if not d['crossing'])/16 for k in ('uni','bi','tri','bi_a1','laminar')}
        res[row]=dict(per_order=per,D=D, crossing_orders=[k for k,d in per.items() if d['crossing']])
        print('row',row,'crossing orders',res[row]['crossing_orders'])
        print('  D baseline:',{k:round(v,3) for k,v in D.items()})
    json.dump(res,open('../results/a3_baseline_predictions.json','w'),indent=1)

if __name__=='__main__':
    main()
