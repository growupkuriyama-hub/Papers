"""EXPERIMENT ONLY: a mixed target with invisible CF structure around a
visible Dyck core: L_m = { x^n w y^n : w in D_1(a,b), n >= 0, x^n w y^n nonempty }.
x, y are internal letters (invisible to the height observer)."""
from rec_learner import run
from hier_lib import bic_of, in_dyck
import re
def in_Lm(w):
    m = re.fullmatch(r"(x*)([ab]*)(y*)", w)
    return bool(m) and len(m.group(1)) == len(m.group(3)) and in_dyck(m.group(2)) and len(w) > 0
o = lambda w: (bic_of(w, "a", "b"), w[0], w[-1])
K = ["xy", "ab", "xaby", "xxyy", "aabb", "abab"]
run("L_m, height x (first,last)", K, o, in_Lm, "abxy", 8)
run("L_m, height only", K, lambda w: bic_of(w, "a", "b"), in_Lm, "abxy", 8)
