"""L_if = E^{-1}(D_1(a,c)) ∩ R, checked for all words of length <= 13.
R: nonempty, starts with a or p, ends with p, every bigram in {aa,ap,pc,ca,cp}."""
import itertools
from hier_lib import in_ifthen, bic_of
ALLOWED = {"aa", "ap", "pc", "ca", "cp"}
def in_R(w):
    return (len(w) > 0 and w[0] in "ap" and w[-1] == "p"
            and all(w[k:k+2] in ALLOWED for k in range(len(w) - 1)))
def in_char(w):
    return in_R(w) and bic_of(w, call="a", ret="c") == (0, 0) and \
        all(bic_of(w[:k], call="a", ret="c")[0] == 0 for k in range(len(w)+1))
bad = 0; total = 0
for n in range(0, 14):
    for t in itertools.product("acp", repeat=n):
        w = "".join(t); total += 1
        if in_ifthen(w) != in_char(w):
            bad += 1
            if bad < 5: print("MISMATCH", w, in_ifthen(w), in_char(w))
print(f"words checked: {total}, mismatches: {bad}")
