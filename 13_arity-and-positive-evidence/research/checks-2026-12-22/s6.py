exec(open('s4.py').read().split("best=[]")[0])
def learn(seq,s):
    H=set(); K=[]; log=[]
    for w in seq:
        K.append(w)
        if w not in H: H=rec(set(K),s); log.append(('rebuild',w))
        else: log.append(('keep',w))
    return H,log
bad=('aaaaebbbb','aaaebbb','aacbb','aeb','c','aaebb')
H,log=learn(bad,s_p); print(log); print("missing:",sorted(L2-H,key=len)[:5])
good=('aaaaebbbb','aaaebbb','aacbb','aaebb','aeb','c')
H,log=learn(good,s_p); print(log); print("missing:",sorted(L2-H,key=len)[:5])
K5={'aaaaebbbb','aaaebbb','aacbb','aeb','c'}
print("rec K5 e-words:",sorted([w for w in rec(K5,s_p) if 'e' in w],key=len))
print("rec K5+aaebb:",rec(K5|{'aaebb'},s_p)==L2)
# also: does trivial-to-s_c learner have it? check same seqs under s_c
print("s_c bad:",learn(bad,s_c)[0]==L2)
