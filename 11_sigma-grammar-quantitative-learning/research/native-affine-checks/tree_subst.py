"""Independent typed-substitutability checker for finite tree languages (sorts 0, 1 and optionally 2).
Trees: nested tuples (label, child, ...). Observer: dict label -> function on states.
Contexts are identified with their canonical tree (Yoshinaka's function representation coincides here:
the pair (K,t) is recovered from the function Z -> K[Z[t]], so description sets suffice)."""
from collections import defaultdict
from itertools import product

class Checker:
    def __init__(self, ops, states):
        self.ops=ops; self.states=states
        self.tid={}; self.tval=[]; self.tnodes=[]
        self.cid={}; self.ctype=[]
    def intern(self,t):  # returns id for ground tree given as (label, child ids)
        if t not in self.tid:
            lab,ch=t
            self.tid[t]=len(self.tval)
            self.tval.append(self.ops[lab](*[self.tval[c] for c in ch]))
            self.tnodes.append(1+sum(self.tnodes[c] for c in ch))
        return self.tid[t]
    def load(self,tree):
        # flatten tree into node arrays: label, children, parent, subtree id
        lab=[];ch=[];par=[];sid=[]
        def rec(t,p):
            i=len(lab); lab.append(t[0]); ch.append([]); par.append(p); sid.append(None)
            for c in t[1:]: ch[i].append(rec(c,i))
            sid[i]=self.intern((t[0],tuple(sid[c] for c in ch[i])))
            return i
        rec(tree,-1)
        return lab,ch,par,sid
    def cstep(self,lab,pos,sibs,inner):
        key=(lab,pos,sibs,inner)
        if key not in self.cid:
            self.cid[key]=len(self.ctype)
            if inner is None: base=tuple(self.states)   # identity
            else: base=self.ctype[inner]
            f=self.ops[lab]; vals=[self.tval[s] for s in sibs]
            ty=tuple(f(*(vals[:pos]+[base[a]]+vals[pos:])) for a in range(len(self.states)))
            self.ctype.append(ty)
        return self.cid[key]
    def run(self,L,sort2=False):
        D0=defaultdict(set); D1=defaultdict(set); D2=defaultdict(set)
        ty0={}; ty1={}; ty2={}
        for tree in L:
            lab,ch,par,sid=self.load(tree)
            n=len(lab)
            # outer contexts K_v as interned path ids (root -> v), None = identity
            K=[None]*n
            order=list(range(n))
            for v in order:
                for pos,c in enumerate(ch[v]):
                    sibs=tuple(sid[x] for j,x in enumerate(ch[v]) if j!=pos)
                    K[c]=('K',K[v],lab[v],pos,sibs)
            Kid={}
            def kid(k):
                if k is None: return -1
                h=hash(k)
                return k  # tuples are fine as canonical keys (nested)
            for v in range(n):
                D0[sid[v]].add(K[v]); ty0[sid[v]]=self.tval[sid[v]]
            # sort 1: Z_{v,w}: walk up from w
            for w in range(n):
                Z=None; ty1[Z]=tuple(self.states); D1[None].add((K[w],sid[w]))
                c=w; v=par[w]
                while v!=-1:
                    pos=ch[v].index(c)
                    sibs=tuple(sid[x] for j,x in enumerate(ch[v]) if j!=pos)
                    Z=self.cstep(lab[v],pos,sibs,Z)
                    ty1[Z]=self.ctype[Z]
                    D1[Z].add((K[v],sid[w]))
                    c=v; v=par[v]
            if sort2:
                desc=[None]*n
                def subtree_nodes(v):
                    out=[v]
                    for c in ch[v]: out+=subtree_nodes(c)
                    return out
                anc=[set() for _ in range(n)]
                for v in range(n):
                    u=v
                    while u!=-1: anc[v].add(u); u=par[u]
                for v in range(n):
                    sub=subtree_nodes(v)
                    for w1 in sub:
                        for w2 in sub:
                            if w1==w2 or w1 in anc[w2] or w2 in anc[w1]: continue
                            def build(x):
                                if x==w1: return 'X1'
                                if x==w2: return 'X2'
                                if w1 not in subtree_set[x] and w2 not in subtree_set[x]: return sid[x]
                                return (lab[x],tuple(build(c) for c in ch[x]))
                            subtree_set=None
                            # compute descendant sets lazily
                            subtree_set={x:set(subtree_nodes(x)) for x in sub}
                            Zt=build(v)
                            if Zt not in ty2:
                                def ev(t,a,b):
                                    if t=='X1': return a
                                    if t=='X2': return b
                                    if isinstance(t,int): return self.tval[t]
                                    return self.ops[t[0]](*[ev(c,a,b) for c in t[1]])
                                ty2[Zt]=tuple(ev(Zt,a,b) for a in self.states for b in self.states)
                            D2[Zt].add((K[v],sid[w1],sid[w2]))
        res=[]
        for D,ty in ((D0,ty0),(D1,ty1),(D2,ty2)):
            byc=defaultdict(dict); viol=[]
            for s,cs in D.items():
                for c in cs:
                    o=byc[c].setdefault(ty[s],s)
                    if D[o]!=cs: viol.append((o,s,c))
            res.append((len(D),sum(map(len,D.values())),len(viol),viol[:1]))
        return res
