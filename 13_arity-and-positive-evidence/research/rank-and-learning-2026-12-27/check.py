"""Finite regression checks for the two notes. No dependencies beyond Python 3.10."""
from itertools import combinations, product
from collections import Counter

def edges(f, n):
    if n == 4:
        assert f >= 3
        base = list(combinations(range(4), 2)) * 2
    else:
        base = [(v, (v+i)%n) for v in range(n) for i in (1,2)]
    return base + [(v, (v+1)%n) for v in range(n)] * (f - len(base)//n)

def cuts():
    w = [0,1,2,3,4,0,2,4,1,3]
    assert sorted(tuple(sorted(e)) for e in zip(w, w[1:]+w[:1])) == list(combinations(range(5),2))
    count = 0
    for f in range(2,9):
        for n in range(5 if f==2 else 4,16):
            graph = edges(f,n)
            assert Counter(x for e in graph for x in e) == {v:2*f for v in range(n)}
            # Anchor vertex 0 in the complement, so each undirected cut occurs once.
            for mask in range(0,1<<n,2):
                if 2 <= mask.bit_count() <= n-2:
                    assert sum(((mask>>a)^(mask>>b))&1 for a,b in graph) > 2*f
                    count += 1
    return count

def reduction(word):
    # Two letters, trivial typing. Short key length 5.
    keys, counts, buf = [], Counter(), ''
    for a in word:
        buf += a
        if len(buf)<5:
            continue
        z=buf
        i,j=next((i,j) for i,j in combinations(range(1,4),2) if z[i]==z[j])
        if not counts[z]:
            keys.append(z)
            buf=''
        else:
            buf=z[:i]+z[j:]
        counts[z]+=1
        assert len(buf)<5
    ans=''
    for z in keys:
        i,j=next((i,j) for i,j in combinations(range(1,4),2) if z[i]==z[j])
        ans+=z[:i]+z[i:j]*counts[z]+z[j:]
    return ans+buf

def normal():
    count=0
    for length in range(16):
        for letters in product('ab',repeat=length):
            w=''.join(letters)
            v=reduction(w)
            assert Counter(w)==Counter(v)
            # Test against the balanced language, in all dimensions for trivial typing.
            assert (w.count('a')==w.count('b')) == (v.count('a')==v.count('b'))
            count+=1
    return count

def placements():
    # Compare threshold formula with independent enumeration of nonadjacent factors.
    count=0
    for u in ('a','ab','aba','abaa'):
        m=len(u)
        for d in (1,2,3):
            for spec in product(list(product(range(m),range(1,5))),repeat=d):
                chosen=[]
                end=-1
                for phase,length in spec:
                    start=end+1
                    start+=(phase-start)%m
                    chosen.append((start,length))
                    end=start+length
                guard=(end+m-1)//m
                for n in range(1,guard+2):
                    w=u*n
                    ends={-1}
                    for phase,length in spec:
                        ends={start+length for last in ends for start in range(last+1,len(w)-length+1) if start%m==phase}
                    assert bool(ends)==(n>=guard)
                    if ends:
                        # Simultaneously grow all chosen factors by one period.
                        v=w
                        for i,length in reversed(chosen):
                            rotated=u[i%m:]+u[:i%m]
                            longer=(rotated*(length+1))[:length+m]
                            assert longer[:length]==w[i:i+length]
                            v=v[:i]+longer+v[i+length:]
                        assert v==u*(n+d)
                    count+=1
    return count

if __name__=='__main__':
    print('anchored cuts:',cuts())
    print('normal form count checks:',normal())
    print('phase and guard checks:',placements())
