# Exact sizes of the Section 8 witnesses (negated projection, implication):
# |t_n| (the removed all-b member), the c-only member, and the true minimum over L_n and over L_n minus t_n.
P=lambda j:2**(j+1)-1
spec={'neg':(P(10),{'u':2+P(2)+P(0),'b':2+P(6)+P(4),'c':1+P(8)}),
      'imp':(1+P(8)+1,{'u':2+P(5)+P(3),'b':2+P(6)+P(2),'c':1+P(4)})}
INF=float('inf')
for kind,(base,w) in spec.items():
    M=w['u']; N=INF; T=w['u']   # M: min word cost at level, N: min with at least one c, T: all-b cost
    for n in range(1,8):
        M,N,T=(min(2*w['b']+2*M, 2*w['c']+M),
               min(2*w['c']+M, 2*w['b']+M+N),
               2*w['b']+2*T)
        conly=base+w['u']+2*n*w['c']
        print(kind,'n=%d |t_n|=%d  c-only=%d  min(L_n)=%d  min(L_n minus t_n)=%d  t_n_is_minimum=%s'%(n,base+T,conly,base+M,base+N,base+T==base+M))
print('closed forms: neg |t_n| = 1727 + 330*2^n, c-only = 2057 + 1024 n; imp |t_n| = 241 + 352*2^n, c-only = 593 + 64 n')
