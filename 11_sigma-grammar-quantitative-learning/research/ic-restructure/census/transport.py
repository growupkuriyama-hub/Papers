"""Finite test of a bounded, explicit search policy, not a decision of H."""
import argparse
import csv
import gzip
import itertools as it
import json
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from census import grammar, ground

@lru_cache(None)
def words(n):
    if n == 0:
        return ((0,),)
    w = words(n-1)
    return tuple((1,)+x+y+(1,) for x in w for y in w) + tuple((2,)+x+(2,) for x in w)

def tree(data):
    return (data[0],*(tree(x) for x in data[1]))

def frames(data):
    return tuple((a,i,None if t is None else tree(t)) for a,i,t in data[1])

def expand(a, s):
    for lab,pos,tag in reversed(s):
        a = (lab,a) if tag is None else ((lab,a,tag) if pos == 0 else (lab,tag,a))
    return a

def ops_for(k,us,f,cs):
    ops = [lambda x=x:x for x in cs]
    ops += [lambda x,u=u:u[x] for u in us]
    if f:
        ops.append(lambda x,y:f[k*x+y])
    return ops

def lists(code, a, n):
    return [(w,expand(a,tuple(it.chain.from_iterable(code[i] for i in w)))) for w in words(n)]

def check(k, ops, all_trees, retain):
    """Return first witness: orientation of the missing incidence is explicit."""
    T, vals, C, maps, K = {}, [], {}, [tuple(range(k))], {}
    D = [defaultdict(set) for _ in (0,1)]
    # Only in this local checker, -1 means unconstrained outer-prefix root.
    def term(t):
        if t not in T:
            ch = [term(c) for c in t[1:]]
            T[t] = len(vals)
            vals.append(ops[t[0]](*(vals[x] for x in ch)))
        return T[t]
    # Intern the physical frame separately from its value; equal side-state
    # trees are not equal syntactic frames.
    def visit(t, outside, trail, prefixes):
        node = term(t)
        D[0][node].add(outside)
        frag = 0
        D[1][frag].add((outside,node))
        for i in range(len(trail)-1,-1,-1):
            lab, p, sib = trail[i]
            key = lab,p,sib,frag
            if key not in C:
                C[key] = len(maps)
                maps.append(tuple(ops[lab](x) if sib is None else
                                  (ops[lab](x,vals[sib]) if p==0 else ops[lab](vals[sib],x))
                                  for x in maps[frag]))
            frag = C[key]
            D[1][frag].add((prefixes[i],node))
        for i,c in enumerate(t[1:]):
            sib = term(t[2-i]) if len(t)==3 else None
            key = outside,t[0],i,sib
            visit(c,K.setdefault(key,len(K)),trail+[(t[0],i,sib)],prefixes+[outside])
    filtered = [t for t in sorted(set(all_trees)) if retain(vals[term(t)])]
    for t in filtered:
        visit(t,-1,[],[])
    for d, m in enumerate((vals,maps)):
        by_ctx = {}
        for value, contexts in D[d].items():
            for c in sorted(contexts):
                other = by_ctx.setdefault((m[value],c),value)
                if contexts != D[d][other]:
                    tinv = {v:k for k,v in T.items()}
                    kinv = {v:k for k,v in K.items()}
                    cinv = {v:k for k,v in C.items()}
                    def frame(lab,p,sib):
                        return lab,p,None if sib is None else tinv[sib]
                    def outer(j):
                        if j == -1:
                            return []
                        i,lab,p,sib = kinv[j]
                        return outer(i)+[frame(lab,p,sib)]
                    def inner(j):
                        if j == 0:
                            return []
                        lab,p,sib,i = cinv[j]
                        return [frame(lab,p,sib)]+inner(i)
                    def env(c):
                        return outer(c) if d==0 else (outer(c[0]),tinv[c[1]])
                    one,two = value,other
                    if not contexts-D[d][other]:
                        one,two = two,one
                    diff = sorted(D[d][one]-D[d][two])[0]
                    object_ = tinv.__getitem__ if d==0 else inner
                    return dict(sort=d,type=m[value], first=object_(one),second=object_(two),
                                shared=env(c),only_first=env(diff))
    return None

def try_code(k,ops,code,a,x,y,max_n):
    # Rare/competitor fibre pattern is checked at each tested n.
    def ev(t):
        return ops[t[0]](*(ev(c) for c in t[1:]))
    for n in range(1,max_n+1):
        labeled = lists(code,a,n)
        for w,t in labeled:
            if ev(t) != (y if 2 in w else x):
                return dict(n=n,error='wrong output or collision')
        data = [t for _,t in labeled]
        if len(data) != len(set(data)):
            return dict(n=n,error='not injective')
        for filt in (False,True):
            witness = check(k,ops,data,lambda v:not filt or v!=x)
            if witness:
                return dict(n=n,filtered=filt,witness=witness)
    return None

def run(source,out,k,max_n,pad):
    counts=Counter()
    with gzip.open(source,'rt',encoding='utf-8') as r:
        for line_num,row in enumerate(csv.DictReader(r),1):
            us,f,cs,_,_,cat,details=map(json.loads,row.values())
            if cat!='neutral-code':
                continue
            gt=ground(k,grammar(k,us,f,cs))
            ops=ops_for(k,us,f,cs)
            failed=None
            solved=None
            trials=0
            for d in details:
                if d['q'] is None: continue
                p,q=map(frames,(d['p'],d['q']))
                for z in d['resets']:
                    u=frames(z['code'])
                    for x,a in z['anchors']:
                        for pp,qq in ((p,q),(q,p),(p+p,q+q),(p+q,q+p),(p,q+q),
                                      (p+p,q),(p+p+q,p+q+q))[:pad]:
                            for _,at in gt[x]:
                                code=(pp,qq,u)
                                trials+=1
                                error=try_code(k,ops,code,tree(at),x,z['z'][x],max_n)
                                if error is None:
                                    solved=dict(code=code,anchor=tree(at),e=d['e'],z=z['z'])
                                    break
                                if failed is None:
                                    failed=dict(code=code,anchor=tree(at),**error)
                            if solved: break
                        if solved: break
                    if solved: break
                if solved: break
            result='PASS' if solved else 'FAIL'
            counts[result]+=1
            out.writerow([line_num,k,result,max_n,trials,json.dumps(solved or failed,separators=(',',':'))])
    return dict(sorted(counts.items()))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('sources',nargs='+',type=Path)
    p.add_argument('--output',required=True)
    p.add_argument('--max-n',type=int,default=2)
    p.add_argument('--padding',type=int,default=7)
    a=p.parse_args()
    with open(a.output,'w',encoding='utf-8',newline='') as raw:
        out=csv.writer(raw)
        for s in a.sources:
            out.writerow(['source',s.name])
            out.writerow(['row','states','result','requested_n','trials','successful_code_or_first_failure'])
            print(s.name,run(s,out,int(s.name[0]),a.max_n,a.padding),flush=True)

if __name__=='__main__':
    main()
