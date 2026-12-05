#!/usr/bin/env python3
"""Compare 06 laminar reach (fixed fan-out-2 learner) with n-gram support closures
on X_{2,4} for all 13 unimodular shape reps x 24 slot orders.
Word for physical vector y: a_0..a_3 b_0..b_3, letters position-specific (a_{j,y_j}, b_{j,y_j}).
n-gram support closure: set of cube vectors whose full 8-token word (with BOS/EOS) has every
n-gram occurring in some training word."""
import sys, json, itertools
sys.path.insert(0, '.')
from ofet_audit_v32 import PAPER_ROWS, PERMS, transform_sample, laminar_reach, R

def word(v):
    bits=[(v>>j)&1 for j in range(R)]
    return ['BOS']+[f'a{j}{bits[j]}' for j in range(R)]+[f'b{j}{bits[j]}' for j in range(R)]+['EOS']

def ngram_closure(sample, n):
    grams=set()
    for v in sample:
        w=word(v)
        for i in range(len(w)-n+1): grams.add(tuple(w[i:i+n]))
    out=set()
    for v in range(16):
        w=word(v)
        if all(tuple(w[i:i+n]) in grams for i in range(len(w)-n+1)): out.add(v)
    return frozenset(out)

def ahalf_bigram(sample):
    # only adjacencies inside the a-half (no junction)
    pairs={ (j,(v>>j)&1,(v>>(j+1))&1) for v in sample for j in range(R-1)}
    return frozenset(v for v in range(16) if all((j,(v>>j)&1,(v>>(j+1))&1) in pairs for j in range(R-1)))

def main():
    rows=[]
    agree={2:0,3:0,'lin2':0}; total=0
    for ri,row in enumerate(PAPER_ROWS,1):
        for p in PERMS:
            s=transform_sample(row,p)
            lam=laminar_reach(s)
            b2=ngram_closure(s,2); b3=ngram_closure(s,3); l2=ahalf_bigram(s)
            total+=1
            agree[2]+= (lam==b2); agree[3]+=(lam==b3); agree['lin2']+=(lam==l2)
            rows.append(dict(row=ri,perm=''.join(map(str,p)),sample=list(s),laminar=sorted(lam),
                bigram=sorted(b2),trigram=sorted(b3),ahalf_bigram=sorted(l2),
                n_lam=len(lam),n_bi=len(b2),n_tri=len(b3),n_lin2=len(l2),
                lam_eq_bi=lam==b2,lam_sub_bi=lam<=b2,bi_sub_lam=b2<=lam))
    json.dump(rows,open('../results/a0_ngram_vs_laminar.json','w'),indent=0)
    print('total',total,'agree',agree)
    # per-row summary
    from collections import defaultdict
    summ=defaultdict(lambda: defaultdict(int))
    for r in rows:
        summ[r['row']][(r['n_lam'],r['n_bi'],r['n_tri'],r['lam_eq_bi'],r['lam_sub_bi'],r['bi_sub_lam'])]+=1
    for k in sorted(summ): print(k, dict(summ[k]))

if __name__=='__main__':
    main()
