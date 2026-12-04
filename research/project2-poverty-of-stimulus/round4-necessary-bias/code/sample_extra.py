"""Exploratory addition (after first run): 40-item audit sample of DECL_CX_NOAUX, needed to correct rho_noaux."""
import random, sys
from corpus_r4 import main
r = main(sys.argv[1])
xs = r['ex']['DECL_CX_NOAUX']
print(f"-- DECL_CX_NOAUX (n={len(xs)})")
for i, s in enumerate(random.Random(20261205).sample(xs, 40)):
    print(f"   {i+1:2d}. {s}")
