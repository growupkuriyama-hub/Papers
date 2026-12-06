"""Marker-free width-one search over all L on three letters."""
from collections import deque
from itertools import product

def edges(mask, k):
    return [(q//k,q%k) for q in range(k*k) if mask>>q&1]

def profile(P,k):
    E=edges(P,k)
    J={a for pair in E for a in pair}
    return J,{a for a,b in E},{b for a,b in E}

def hypothesis(L,P,k):
    J,X,Y=profile(P,k)
    out={a:{b for x,b in edges(L,k) if x==a} for a in J}
    inc={b:{a for a,y in edges(L,k) if y==b} for b in J}
    sides=[out[a]&J for a in X]+[inc[b]&J for b in Y]
    return sum(1<<(a*k+b) for a,b in edges(L,k) if a in J and b in J and
               any((b in Q and Q<=out[a]) or (a in Q and Q<=inc[b]) for Q in sides))

def reach(L,k):
    seen={(0,0)}
    todo=deque(seen)
    previous={(0,0):None}
    H={0:0}
    while todo:
        D,P=state=todo.popleft()
        h=H[P] if P in H else H.setdefault(P,hypothesis(L,P,k))
        for a,b in edges(L,k):
            w=1<<(a*k+b); d=D|w
            t=(d,P if h&w else d)
            if t not in seen:
                seen.add(t);todo.append(t);previous[t]=(state,w)
    return H,previous

def cases(k, cap=None):
    for population in range(2,(cap or k*k)+1):
        tested=0
        candidates=0
        for L in range(1,1<<(k*k)):
            if L.bit_count()!=population:continue
            J,_,_=profile(L,k)
            # Exclude every language with a compulsory reset marker:
            # for each word there must be an alternative positive carrier of both letters.
            if any(profile(L^(1<<(a*k+b)),k)[0]!=J for a,b in edges(L,k)):continue
            H=pr=None
            tested+=1
            for a,b in edges(L,k):
                q=1<<(a*k+b)
                # At the *full* alphabet, each role alone exposes one side.
                side=[{y for x,y in edges(L,k) if x==a},{x for x,y in edges(L,k) if y==b}]
                def generates(word):
                    x,y=word
                    Q=[{j for i,j in edges(L,k) if i==x},{i for i,j in edges(L,k) if j==y}]
                    return any((b in t and t<=side[0]) or (a in t and t<=side[1]) for t in Q)
                P=sum(1<<(x*k+y) for x,y in edges(L,k) if not generates((x,y)))
                if profile(P,k)[0]!=J:continue
                W=hypothesis(L,P,k)
                assert W&q==0
                candidates+=1
                if H is None: H,pr=reach(L,k)
                if not any(h not in (0,L) and h&W==W for h in H.values()):
                    print('Counterexample',k,'L',edges(L,k),'q',(a,b),'Pq',edges(P,k),'W',edges(W,k),'#states',len(pr))
                    print('reachable bad outputs:',[edges(h,k) for h in sorted(set(H.values())-{0,L})])
                    return
        print('population',population,'targets',tested,'maximal candidate pools',candidates,flush=True)
    print('No marker-free saturation false negative at',k,'up to',cap or k*k,'words')
if __name__=='__main__':
    for k in (3,4):
        checked=certified=trivial=0
        first_bad=first_good=None
        for L in range(1,1<<(k*k)):
            E=edges(L,k); J=profile(L,k)[0]
            if any(profile(L^(1<<(a*k+b)),k)[0]!=J for a,b in E):continue
            R={a:{b for x,b in E if x==a} for a in J}
            C={b:{a for a,y in E if y==b} for b in J}
            for a,b in E:
                P=sum(1<<(x*k+y) for x,y in E if not any(
                    (b in Q and Q<=R[a]) or (a in Q and Q<=C[b]) for Q in (R[x],C[y])))
                if profile(P,k)[0]!=J:continue
                checked+=1
                cert=any(not (hypothesis(L,P^e,k)&e)
                         for x,y in edges(P,k) for e in [1<<(x*k+y)])
                equal=hypothesis(L,P,k)==P
                trivial+=not cert and equal
                if cert or equal:
                    certified+=1
                    if not first_good:first_good=(E,(a,b),edges(P,k))
                elif not first_bad:first_bad=(E,(a,b),edges(P,k))
        print(k,'combined test',certified,'of',checked,'admissible missing-edge pools; equality-only',trivial,flush=True)
        print('first success',first_good,'first failure',first_bad,flush=True)
