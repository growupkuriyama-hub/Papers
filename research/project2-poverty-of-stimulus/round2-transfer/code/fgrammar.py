"""Grammar family F (Round 2) with an Earley recognizer and a bounded enumerator.

Core grammar F:
  U  -> S | S and U                      (sentence coordination)
  S  -> NP Aux VP
  NP -> the N | NP RC                    (RC stacking allowed)
  RC -> who Aux VP | who NP Aux Vt       (subject / object relative; centre embedding)
  VP -> Vi | Vt NP | Vc that S           (intransitive / transitive / clausal complement)
Optional extensions (flags):
  POSS: S -> Poss N Aux VP ; Poss -> the N 's     (weight-restricted possessive subject)
  LDX : RC -> who NP Aux Vc that NP Aux Vt         (long-distance object relative, one level)
  PUT : VP -> put NP in NP                         (object with material on both sides)
Target construction (questions): Q -> Aux NP VP.

Terminals are kept small; NOUNS_TRAIN / NOUNS_ALL allow a held-out noun.
"""
from functools import lru_cache
from itertools import product

AUX = ['can']
VI = ['swim']
VT = ['see']
VC = ['say']


def make_grammar(nouns=('boy', 'girl'), aux=None, poss=False, ldx=False, put=False):
    aux = aux or AUX
    G = {
        'U': [['S'], ['S', 'and', 'U']],
        'S': [['NP', 'Aux', 'VP']],
        'NP': [['the', 'N'], ['NP', 'RC']],
        'RC': [['who', 'Aux', 'VP'], ['who', 'NP', 'Aux', 'Vt']],
        'VP': [['Vi'], ['Vt', 'NP'], ['Vc', 'that', 'S']],
        'N': [[n] for n in nouns],
        'Aux': [[a] for a in aux],
        'Vi': [[v] for v in VI],
        'Vt': [[v] for v in VT],
        'Vc': [[v] for v in VC],
        'Q': [['Aux', 'NP', 'VP']],
    }
    if poss:
        G['S'].append(['Poss', 'N', 'Aux', 'VP'])
        G['Poss'] = [['the', 'N', "'s"]]
    if put:
        G['VP'].append(['put', 'NP', 'in', 'NP'])     # two-sided (interior) object position
    if ldx:
        G['RC'].append(['who', 'NP', 'Aux', 'Vc', 'that', 'NP', 'Aux', 'Vt'])
    return G


class Earley:
    def __init__(self, G):
        self.G = G
        self.nts = set(G)

    def recognize(self, toks, start='U'):
        toks = list(toks)
        n = len(toks)
        chart = [set() for _ in range(n + 1)]
        G = self.G
        for rhs in G[start]:
            chart[0].add((start, tuple(rhs), 0, 0))
        for i in range(n + 1):
            agenda = list(chart[i])
            while agenda:
                (A, rhs, dot, org) = agenda.pop()
                if dot < len(rhs):
                    X = rhs[dot]
                    if X in self.nts:
                        for r in G[X]:
                            it = (X, tuple(r), 0, i)
                            if it not in chart[i]:
                                chart[i].add(it)
                                agenda.append(it)
                        # nullable not used in F
                        # completion against already-finished X at i (for left recursion)
                        for (B, rb, db, ob) in list(chart[i]):
                            if B == X and db == len(rb) and ob == i:
                                it = (A, rhs, dot + 1, org)
                                if it not in chart[i]:
                                    chart[i].add(it)
                                    agenda.append(it)
                    elif i < n and toks[i] == X:
                        chart[i + 1].add((A, rhs, dot + 1, org))
                else:
                    for (B, rb, db, ob) in list(chart[org]):
                        if db < len(rb) and rb[db] == A:
                            it = (B, rb, db + 1, ob)
                            if it not in chart[i]:
                                chart[i].add(it)
                                agenda.append(it)
        return any(A == start and dot == len(rhs) and org == 0 for (A, rhs, dot, org) in chart[n])


def enumerate_lang(G, maxlen):
    """dict nonterminal -> dict length -> set of token tuples (all strings up to maxlen)."""
    nts = list(G)
    tab = {A: {k: set() for k in range(maxlen + 1)} for A in nts}
    changed = True
    while changed:
        changed = False
        for A in nts:
            for rhs in G[A]:
                for k in range(1, maxlen + 1):
                    new = set(_expand(rhs, k, tab, G))
                    if not new <= tab[A][k]:
                        tab[A][k] |= new
                        changed = True
    return tab


def _expand(rhs, k, tab, G):
    if not rhs:
        if k == 0:
            yield ()
        return
    X, rest = rhs[0], rhs[1:]
    if X not in G:
        if k >= 1:
            for tail in _expand(rest, k - 1, tab, G):
                yield (X,) + tail
        return
    for j in range(1, k - len(rest) + 1):
        if not tab[X][j]:
            continue
        tails = list(_expand(rest, k - j, tab, G))
        if not tails:
            continue
        for h in tab[X][j]:
            for t in tails:
                yield h + t


def all_of(tab, A):
    s = set()
    for v in tab[A].values():
        s |= v
    return s
