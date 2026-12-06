from pathlib import Path
src=Path('r5n-sat-role-check.py').read_text()
exec(src.split('\nfor k in (2,3):')[0])
L=frozenset('ab ad ba bc be ca cc ce da dc ec ed'.split())
A='ba be ca ce da'.split()
for order,missing in [(A+['ad','ed'],'ec'),(A+['ed','ad'],'ab')]:
 D=P=H=frozenset()
 for w in order:
  D=D|{w}
  if not D<=H: P=D
  H=literal(L,P,D,1,1)
 assert H==L-{missing},(order,missing,H)
 assert literal(L,D,D,1,1)==L
 print(' '.join(order),'pool',' '.join(sorted(P)),'misses',missing)
