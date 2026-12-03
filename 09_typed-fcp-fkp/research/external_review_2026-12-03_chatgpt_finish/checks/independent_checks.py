"""Independent exhaustive checks; standard library only. Run python3 -I independent_checks.py."""
from functools import cache
from itertools import product

@cache
def levels(n):
    if n == 0:
        return frozenset({'a'})
    prev = levels(n-1)
    return frozenset({'<'+x+'>' for x in prev} | {'['+x+y+']' for x,y in product(prev, repeat=2)})

def clean(n):
    x = 'a'
    for _ in range(n): x = '['+x+x+']'
    return x

def unary(n): return '<'*n+'a'+'>'*n

def spine(n):
    x = 'a'
    for j in range(n): x = '['+x+unary(j)+']'
    return x

print('Q08 intersection-only counterexample')
n=20
l=(n+1)**2
p=6*n-4
rhs=22*n-18
assert (l+1)*rhs <= (l+1)*4*p < 2**(n-2)
print(f'n={n}, ell<={l}, P={p}, exact RHS sum={rhs}, coarse LHS={(l+1)*4*p}, exact LHS={(l+1)*rhs}, required RHS={2**(n-2)}')
print('Q14 two or more marks retained')
for n in range(2,5):
    all_words=levels(n)
    L={w for w in all_words if w.count('<')>=2}
    s=']'*(n-2)
    T='[<a><a>]'+s
    Tc='[<a>[aa]]'+s
    old=clean(2)+s
    w=clean(n)
    assert w.endswith(old)
    R=w[:-len(old)]
    exceptions={z[:-len(T)] for z in L if z.endswith(T) and z[:-len(T)]+Tc not in L}
    assert exceptions=={R}
    assert len(R)==3*2**n-n-10
    assert R+T in L and R+Tc not in L and R+Tc in all_words
    L_literal={w for w in all_words if w.count('<')<2}
    literal={z[:-len(T)] for z in L_literal if z.endswith(T) and z[:-len(T)]+Tc not in L_literal}
    assert not literal
    print(f'n={n}, |L_n|={len(all_words)}, |L>=2|={len(L)}, exceptions={len(exceptions)}, |R|={len(R)}, R={R!r}, literal_delete_ge2_exceptions={len(literal)}')
print('Q09 normalized atoms: exhaustive context candidates for small n')
# Any quotient equal to level i must accept u_i, so enumerate occurrences of u_i only.
for n in range(2,5):
    L=levels(n)-{clean(n)}
    for first, d in [('<',unary(n)),('[',spine(n))]:
        assert d in L and len(d)<=(n+1)**2
        alphabet=first+('[' if first=='<' else '<')+'a]>'
        order={c:i for i,c in enumerate(alphabet)}
        def wordkey(w): return (len(w),tuple(order[c] for c in w))
        def ctxkey(c): return (wordkey(c[0]),wordkey(c[1]))
        for i in range(n):
            v=unary(i)
            contexts={(w[:j],w[j+len(v):]) for w in L for j in range(len(w)-len(v)+1) if w.startswith(v,j)}
            # Node replacement lemma guarantees every candidate accepts all marked level-i terms;
            # it accepts all level-i terms iff clean(i) is also accepted. Check exact quotient by scanning L.
            candidates=sorted((p,q) for p,q in contexts if p+clean(i)+q in L)
            c=min(candidates,key=ctxkey)
            p,q=c
            assert d.startswith(p) and d.endswith(q) and len(p)+len(q)<=len(d)
            quot={w[len(p):len(w)-len(q) if q else None] for w in L if len(w)>=len(p)+len(q) and w.startswith(p) and w.endswith(q)}
            assert quot==levels(i),(n,i,c)
            # Every equal quotient is a candidate, so the minimum candidate is the minimum equal quotient.
        print(f'n={n}, first={first}, |d|={len(d)}, all {n} non-root level atoms verified; root atom trivial')
print('All checks passed.')
