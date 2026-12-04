#!/usr/bin/env python3
"""E6 (exploratory, post hoc on Dryer data already seen): tiers by the CCG rule set needed.
tier0 = Av(213,312) (no crossed composition), tier1 = Av(213)\\tier0 (+ >Bx), tier2 = Sep\\Av(213) (+ <Bx),
tier3 = non-separable (beyond CCG). Also the mirror-image tiering (Av(312) instead of Av(213)).
Usage: python3 -I e6_tiers.py /path/to/dryerorder/cldf"""
import sys, os, json, csv, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
def cont(p, pat):
    for idx in itertools.combinations(range(len(p)), len(pat)):
        s=[p[i] for i in idx]; o=sorted(s)
        if tuple(o.index(x)+1 for x in s)==pat: return True
    return False
def tier(p, a=(2,1,3), b=(3,1,2)):
    if cont(p,(2,4,1,3)) or cont(p,(3,1,4,2)): return 3
    if not cont(p,a) and not cont(p,b): return 0
    if not cont(p,a): return 1
    return 2
cldf=sys.argv[1]
LAB={'Dem':1,'Num':2,'A':3,'N':4}
codes={r['ID']:r['Name'] for r in csv.DictReader(open(os.path.join(cldf,'codes.csv')))}
langs={r['ID']:r for r in csv.DictReader(open(os.path.join(cldf,'languages.csv')))}
L=collections.Counter(); G=collections.defaultdict(set)
for r in csv.DictReader(open(os.path.join(cldf,'values.csv'))):
    if r['Parameter_ID']=='Table1':
        p=tuple(LAB[x] for x in codes[r['Code_ID']].split('-')); L[p]+=1; G[p].add(langs[r['Language_ID']]['Genus'])
out={}
for name,(a,b) in {'Av213-based':((2,1,3),(3,1,2)),'Av312-based (mirror image)':((3,1,2),(2,1,3))}.items():
    rows=collections.defaultdict(list)
    for p in itertools.permutations(range(1,5)): rows[tier(p,a,b)].append(p)
    print(name)
    res={}
    for t in range(4):
        ps=rows[t]; nl=sum(L[p] for p in ps); ng=sum(len(G[p]) for p in ps); att=sum(1 for p in ps if L[p]>0)
        print(f"  tier{t}: {len(ps):2d} orders, attested {att:2d}, languages {nl:3d} (mean {nl/len(ps):6.2f}), genus-tokens {ng:3d} (mean {ng/len(ps):5.2f})")
        res[t]=dict(orders=[''.join(map(str,p)) for p in ps],attested=att,languages=nl,mean_lang=nl/len(ps),genus_tokens=ng,mean_genus=ng/len(ps))
    out[name]=res
json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'out','e6_tiers.json'),'w'),indent=1)
