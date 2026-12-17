# Direct check of the sort-two obstruction (Section 8, 'Why parameter bound one matters')
def perfect(j):
    t=('a',)
    for _ in range(j): t=('f',t,t)
    return t
P=[perfect(j) for j in range(11)]
Lj=lambda j,x:('f',x,P[j])          # left-hole phase L_j
R8=lambda x:('f',P[8],x)
def phases(word,base):               # word: list of ints (j for L_j, 'R' for R_8), top first
    t=base
    for p in reversed(word): t=R8(t) if p=='R' else Lj(p,t)
    return t
L1={phases([4,6,0,2,0,2,4,6],P[10]), phases(['R',0,2,'R'],P[10])}
val=lambda t: 0 if t[0]=='a' else 1-val(t[1])
Z1=lambda x,y: Lj(0,Lj(2,('f',y,x)))
Z2=lambda x,y: ('f',Lj(2,Lj(0,y)),x)
for name,Z in (('Z1',Z1),('Z2',Z2)):
    print(name,'type (x,y)->',[val(Z(perfect(a) if a else ('a',),perfect(b) if b else ('a',))) for a in (0,1) for b in (0,1)])
app1=lambda Z: phases([4,6], Z(P[0], phases([2,4,6],P[10])))
app2=lambda Z: phases([4,6,0,2], Z(P[4], phases([6],P[10])))
for name,Z in (('Z1',Z1),('Z2',Z2)):
    print(name,'application1 accepted:',app1(Z) in L1,' application2 accepted:',app2(Z) in L1)
