"""Directly check raw intervals and placements; not a full encoded CFG parser."""
from itertools import product
h=1
B=2*h+3
block=6*B
roles=('ab','cd','ef')
def encode(i,v):
    motif='11'+''.join('0'+x for x in f'{v:0{h}b}')+'0'
    return ''.join(roles[i][int(x)] for x in motif)*6
names=[encode(i,v) for i,v in product(range(3),range(2))]
windows=[{w[j:j+B] for j in range(B)} for w in names]
assert sum(map(len,windows))==len(set.union(*windows))==30
L=[''.join(encode(i,x) for i,x in enumerate(t))
   for t in product(range(2),repeat=3) if sum(t)%2==0]
short=long=0
for w in L:
    for left in range(len(w)+1):
        for right in range(left,len(w)+1):
            u=w[left:right]
            hits=sum(max(0,min(right,(i+1)*block)-max(left,i*block))>=B
                     for i in range(3))
            if hits<2:
                short+=1
                assert [v for v in L if v.startswith(w[:left]) and
                        v.endswith(w[right:])]==[w]
            else:
                long+=1
                positions=[(v,j) for v in L for j in range(len(v)-len(u)+1)
                           if v[j:j+len(u)]==u]
                assert positions==[(w,left)]
print('distinct cyclic windows:',len(set.union(*windows)))
print('raw intervals:',short+long,'singleton:',short,'forced position/carrier:',long)
