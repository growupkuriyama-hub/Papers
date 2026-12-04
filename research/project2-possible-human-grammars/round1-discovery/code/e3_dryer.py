#!/usr/bin/env python3
"""E3: Dryer (2018) Table 1 counts vs candidate permutation classes.
Usage: python3 -I e3_dryer.py /path/to/dryerorder/cldf
Data: cldf-datasets/dryerorder (CC-BY-4.0). Only aggregate counts are written out.
"""
import csv, sys, os, json, itertools, math, collections

LAB = {'Dem': 1, 'Num': 2, 'A': 3, 'N': 4}

def perm_of(name):
    return tuple(LAB[x] for x in name.split('-'))

def contains(pi, pat):
    for idx in itertools.combinations(range(len(pi)), len(pat)):
        sub = [pi[i] for i in idx]; o = sorted(sub)
        if tuple(o.index(x)+1 for x in sub) == pat: return True
    return False

def blocks(pi, S):
    occ = [x in S for x in pi]
    return sum(1 for i, o in enumerate(occ) if o and (i == 0 or not occ[i-1]))

def wfix(pi):
    n = len(pi); return max(blocks(pi, set(range(k, n+1))) for k in range(1, n+1))

def inversions(pi):
    return sum(1 for i in range(len(pi)) for j in range(i+1, len(pi)) if pi[i] > pi[j])

def medeiros(pi):
    # relabel relative to base order N-A-Num-Dem = (4,3,2,1): base index of label x is 5-x
    q = tuple(5-x for x in pi)
    return not contains(q, (2,3,1))

def fibre_size(pi):
    # computed in e2: fibre of IDes(pi) inside Sep_4
    pos = {x: p for p, x in enumerate(pi)}
    d = tuple(pos[k] < pos[k+1] for k in (1,2,3))
    seps = [p for p in itertools.permutations(range(1,5)) if not (contains(p,(2,4,1,3)) or contains(p,(3,1,4,2)))]
    return sum(1 for p in seps if tuple({x:i for i,x in enumerate(p)}[k] < {x:i for i,x in enumerate(p)}[k+1] for k in (1,2,3)) == d)

STEED = dict(zip('abcdefghijklmnopqrstuvwx',
  [(1,2,3,4),(1,2,4,3),(1,4,2,3),(4,1,2,3),(2,1,3,4),(2,1,4,3),(2,4,1,3),(4,2,1,3),(3,1,2,4),(3,1,4,2),(3,4,1,2),(4,3,1,2),
   (1,3,2,4),(1,3,4,2),(1,4,3,2),(4,1,3,2),(2,3,1,4),(2,3,4,1),(2,4,3,1),(4,2,3,1),(3,2,1,4),(3,2,4,1),(3,4,2,1),(4,3,2,1)]))
CINQUE14 = {STEED[c] for c in 'abcdklnoprstwx'}
RIGID14 = {tuple(int(c) for c in s) for s in
  ['1234','1243','1324','1342','1432','2134','2341','2431','3214','3421','4123','4231','4312','4321']}  # from e2 (exploratory)

def spearman(xs, ys):
    def rank(v):
        o = sorted(range(len(v)), key=lambda i: v[i]); r = [0]*len(v); i = 0
        while i < len(v):
            j = i
            while j+1 < len(v) and v[o[j+1]] == v[o[i]]: j += 1
            for t in range(i, j+1): r[o[t]] = (i+j)/2
            i = j+1
        return r
    a, b = rank(xs), rank(ys); n = len(a)
    ma, mb = sum(a)/n, sum(b)/n
    cov = sum((a[i]-ma)*(b[i]-mb) for i in range(n))
    return cov / math.sqrt(sum((x-ma)**2 for x in a)*sum((y-mb)**2 for y in b))

def main(cldf):
    codes = {r['ID']: r['Name'] for r in csv.DictReader(open(os.path.join(cldf, 'codes.csv')))}
    langs = {r['ID']: r for r in csv.DictReader(open(os.path.join(cldf, 'languages.csv')))}
    vals = list(csv.DictReader(open(os.path.join(cldf, 'values.csv'))))
    L = collections.Counter(); G = collections.defaultdict(set); F = collections.defaultdict(set); who = collections.defaultdict(list)
    for r in vals:
        if r['Parameter_ID'] == 'Table1':
            p = perm_of(codes[r['Code_ID']]); lg = langs[r['Language_ID']]
            L[p] += 1; G[p].add(lg['Genus']); F[p].add(lg['Family']); who[p].append(r['Language_ID'])
    allp = list(itertools.permutations(range(1,5)))
    sep = {p for p in allp if not (contains(p,(2,4,1,3)) or contains(p,(3,1,4,2)))}
    classes = {
        'Mirror(wfix<=1)': {p for p in allp if wfix(p) == 1},
        'Medeiros231': {p for p in allp if medeiros(p)},
        'Cinque14': CINQUE14,
        'RigidCCG14(exploratory)': RIGID14,
        'Sep': sep,
        'wfix<=2(TAG-chain)': {p for p in allp if wfix(p) <= 2},
        'All24': set(allp),
    }
    print('Medeiros231 == Cinque14 ?', classes['Medeiros231'] == CINQUE14)
    totL = sum(L.values()); totG = len(set().union(*G.values()))
    res = {}
    for name, C in classes.items():
        outL = sum(L[p] for p in L if p not in C)
        outG = len(set().union(*[G[p] for p in L if p not in C])) if any(p not in C for p in L) else 0
        outF = len(set().union(*[F[p] for p in L if p not in C])) if any(p not in C for p in L) else 0
        unatt = sorted(''.join(map(str,p)) for p in C if L[p] == 0)
        outside = sorted(''.join(map(str,p)) for p in L if p not in C)
        res[name] = dict(size=len(C), attested_inside=sum(1 for p in C if L[p] > 0), viol_langs=outL,
                         viol_genera=outG, viol_families=outF, outside_orders=outside, unattested_members=unatt)
        print(f"{name:26s} |C|={len(C):2d} attested_in={res[name]['attested_inside']:2d} "
              f"violations: langs={outL} genera={outG} fam={outF} outside={outside} unattested_in_C={unatt}")
    # per-order table
    rows = []
    for p in allp:
        rows.append(dict(order='-'.join({1:'Dem',2:'Num',3:'A',4:'N'}[x] for x in p), perm=''.join(map(str,p)),
            langs=L[p], genera=len(G[p]), families=len(F[p]), sep=p in sep, cinque=p in CINQUE14,
            wfix=wfix(p), inv=inversions(p), inv_min=min(inversions(p), 6-inversions(p)),
            fibre=fibre_size(p) if p in sep else None))
    rows.sort(key=lambda r: -r['langs'])
    print('\norder            perm langs genera fam sep cinque wfix inv_min fibre')
    for r in rows:
        print(f"{r['order']:16s} {r['perm']} {r['langs']:5d} {r['genera']:6d} {r['families']:3d} {str(r['sep'])[0]}   {str(r['cinque'])[0]}      {r['wfix']}    {r['inv_min']}      {r['fibre']}")
    # exploratory correlations over separable orders
    S = [r for r in rows if r['sep']]
    lf = [math.log(1+r['genera']) for r in S]
    print('\nEXPLORATORY Spearman over 22 separable orders, log(1+genera) vs:')
    for key in ['fibre', 'inv_min', 'wfix']:
        print(' ', key, round(spearman(lf, [-r[key] for r in S]), 3), '(sign: positive = smaller value, more frequent)')
    # 2413 languages: adjective-is-verb coding
    print('\n2413 (Num-N-Dem-A) languages and Dryer codings of adjectives:')
    det = []
    for lid in who[(2,4,1,3)]:
        lg = langs[lid]
        cod = [codes[r['Code_ID']] for r in vals if r['Language_ID'] == lid and r['Parameter_ID'] in ('Table3','Table4','Table7','Table13')]
        print(' ', lg['Name'], '|', lg['Genus'], '|', lg['Family'], '|', cod)
        det.append(dict(name=lg['Name'], genus=lg['Genus'], family=lg['Family'], codings=cod))
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out'), exist_ok=True)
    json.dump(dict(source='cldf-datasets/dryerorder@9f6b663745555e343239935543387c9f81328890 (CC-BY-4.0)',
                   total_languages=totL, total_genera=totG, classes=res, per_order=rows, lang2413=det),
              open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'e3_dryer.json'), 'w'), indent=1)

if __name__ == '__main__':
    main(sys.argv[1])
