"""Check the rival agreement rules of 01 §2 on one hand-built example per column (O0 strings; number
lexicon for nouns given only to the evaluator).  Each example is (tokens, index of Agr, correct form)."""
NUM = {'key': 's', 'keys': 'p', 'cup': 's', 'cups': 'p', 'golf': 's', 'balls': 'p', 'lot': 's', 'tiles': 'p'}
FORM = {'s': 'is', 'p': 'are'}
EX = {
  'simple DECL':           ('the keys are here .'.split(), 2, 'are'),
  'pre-head noun':         ('the golf balls are here .'.split(), 3, 'are'),
  'Q mismatch':            ('are the keys of the cup here ?'.split(), 0, 'are'),
  'DECL post-head mismatch': ('the keys of the cup are here .'.split(), 5, 'are'),
  'quantified subject':    ('a lot of tiles are here .'.split(), 4, 'are'),
}
SUBJ = {  # subject span (evaluator side; HEAD and SEMANTIC need it)
  'simple DECL': (0, 2, 1), 'pre-head noun': (0, 3, 2), 'Q mismatch': (1, 6, 2),
  'DECL post-head mismatch': (0, 5, 1), 'quantified subject': (0, 4, 1)}
def nouns(t): return [i for i, w in enumerate(t) if w in NUM]
def r_head(name, t, a): return NUM[t[SUBJ[name][2]]]
def r_first(name, t, a): return NUM[t[nouns(t)[0]]]
def r_last(name, t, a):
    s, e, _ = SUBJ[name]; return NUM[t[[i for i in nouns(t) if s <= i < e][-1]]]
def r_nearest(name, t, a): return NUM[t[min(nouns(t), key=lambda i: (abs(i - a), i))]]
def r_semantic(name, t, a):
    s, e, h = SUBJ[name]
    if t[h] == 'lot': return NUM[t[[i for i in nouns(t) if s <= i < e][-1]]]
    return NUM[t[h]]
for rule in (r_head, r_first, r_last, r_nearest, r_semantic):
    row = []
    for name, (t, a, gold) in EX.items():
        row.append(f"{name}:{'o' if FORM[rule(name, t, a)] == gold else 'x'}")
    print(f"{rule.__name__:11s} " + "  ".join(row))
