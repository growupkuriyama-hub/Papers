exec(open('s6.py').read().split("bad=(")[0])
print(sorted(L2-rec({'c','e','aeb','aacbb'},s_p),key=len)[:4])
print(rec({'c','e','aeb','aacbb','aaebb'},s_p)==L2)
H,_=learn(('c','aacbb','e','aeb','aaebb'),s_p); print(H==L2)
H,_=learn(('c','e','aeb'),s_triv); print('acb' in H)
# a^n distinct classes growth for eager Rec_s
