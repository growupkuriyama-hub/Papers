"""DAG-interned exact incidence checker for ranks 0 and 1.

K is a consed root-to-mark path; Z is a consed mark-to-hole path.
For fixed binary f both are determined by the sequence of directions
and the exact sibling-tree ids. The checker expands every occurrence
of each accepted tree (including repeated same-id subtrees).
"""
from collections import defaultdict

def expand(a, frames):
    for label,position,sib in reversed(frames):
        a=(label,a,sib) if position==0 else (label,sib,a)
    return a

def ops_for(k,us,f,cs):
    assert k==2 and not us and len(f)==4
    return [*(lambda s=s:s for s in cs),lambda x,y:f[2*x+y]]

def check(k,ops,trees,retain):
    assert k==2
    memo={}
    states={}
    terms=[]
    vals=[]
    def intern(t):
        key=id(t)
        if key in memo:
            return memo[key]
        triple=(t[0],*(intern(c) for c in t[1:]))
        v=states.get(triple)
        if v is None:
            v=len(terms)
            states[triple]=v
            terms.append(triple)
            vals.append(ops[triple[0]](*(vals[c] for c in triple[1:])))
        memo[key]=v
        return v
    roots=set(map(intern,trees))
    outside={}
    factors={}
    maps=[(0,1)]
    d0=defaultdict(set)
    d1=defaultdict(set)
    trail=[]
    def visit(q,outer):
        d0[q].add(outer)
        z=0
        d1[z].add((outer,q))
        for before,lab,pos,sib in reversed(trail):
            step=(lab,pos,sib,z)
            if step not in factors:
                factors[step]=len(maps)
                s=vals[sib]
                maps.append(tuple(ops[lab](r,s) if pos==0 else ops[lab](s,r)
                                  for r in maps[z]))
            z=factors[step]
            d1[z].add((before,q))
        row=terms[q]
        if len(row)>1:
            lab,left,right=row
            for pos,ch,sib in ((0,left,right),(1,right,left)):
                step=(outer,lab,pos,sib)
                below=outside.setdefault(step,len(outside)+1)
                trail.append(step)
                visit(ch,below)
                trail.pop()
    for root in roots:
        if retain(vals[root]):
            visit(root,0)
    for rank,(d,types) in enumerate(((d0,vals),(d1,maps))):
        by_env={}
        app_ids={}
        for q, apps in d.items():
            sig=app_ids.setdefault(frozenset(apps),len(app_ids))
            for e in apps:
                key=(types[q],e)
                other=by_env.setdefault(key,sig)
                if other!=sig:
                    return dict(sort=rank)
    return None
