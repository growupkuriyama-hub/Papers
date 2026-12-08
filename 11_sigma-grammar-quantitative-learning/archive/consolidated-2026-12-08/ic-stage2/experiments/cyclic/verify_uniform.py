"""Bounded membership checks for the symbolic certificates in uniform_no_go.md."""
from itertools import product

def generate(m,p,q,r,R,S):
    D={"a"*m}
    for _ in range(4):
        D={"a"*p+x+"a"*q+y+"a"*r for x,y in product(D,repeat=2)} | {R+x+S for x in D}
    return D

def ev(w,x,flip,colour):
    for c in w[::-1]:
        x=(x^flip) if c=="a" else colour[c]
    return x

counts=[0,0]
for m,p,q,r,flip,R,S in product(range(1,4),range(3),range(3),range(3),
                                 (0,1),("R","S"),("R","S")):
    V=generate(m,p,q,r,R,S)
    M=[m]
    for _ in range(4):
        M.append(2*M[-1]+p+q+r)
    colour={"R":0,"S":1}
    if p+r:
        x1,x2=3*p,3*p+M[1]+q
        X=M[1]+q
        d=X if flip==0 or (p+r)%2==0 else 3*X+p+r
        # Total exterior length of the one deepest-bracket words.
        C=M[4]-M[1]
        y1,y2=C-x1,C-x2
        # For one reset at V1, its length m+2 includes m internal a's,
        # so the number of a's outside that reset is M4-M1.
        assert y2>=d
        z="a"*x1+R+"a"*m+S+"a"*d
        zp="a"*(x1+d)+R+"a"*m+S
        shared_k,shared_t="","a"*(y1-d)
        sep_k,sep_t="a"*(x2-x1),"a"*(y2-d)
        assert tuple(ev(z,j,flip,colour) for j in (0,1)) == tuple(ev(zp,j,flip,colour) for j in (0,1))
        assert shared_k+z+shared_t in V and shared_k+zp+shared_t in V
        assert sep_k+z+sep_t in V and sep_k+zp+sep_t not in V
        counts[1]+=1
    else:
        s="a"*M[2]+S
        sp="a"*M[1]+S+"a"*(M[2]+q)
        shared_k="a"*(M[3]+q)+R
        sep_k=R+"a"*(M[3]-M[2])
        assert ev(s,0,flip,colour)==ev(sp,0,flip,colour)
        assert shared_k+s in V and shared_k+sp in V
        assert sep_k+s in V and sep_k+sp not in V
        counts[0]+=1
print("Symbolic certificates validated: sort 0 =",counts[0],"; sort 1 =",counts[1])
