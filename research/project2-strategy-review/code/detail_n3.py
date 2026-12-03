import sys
sys.path.insert(0, '.')
from price_of_uncertainty import *
L = doubling(3)
obs = observers(3, "abc")
for w in sorted(L, key=lambda z:(len(z),z)):
    K = L - {w}
    hits = [(k, t, lm) for (k,t,lm) in obs if substitutable(K, (lambda t,lm:(lambda x:h_value(t,lm,x)))(t,lm))]
    if hits:
        k,t,lm = hits[0]
        print(len(w), w, "#obs=",len(hits), "example order",k, "letters",lm, "table",{p:v for p,v in t.items() if 0 not in p})
