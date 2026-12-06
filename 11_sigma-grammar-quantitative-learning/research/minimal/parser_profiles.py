"""Finite check of stack inverses and equal-transition factor profiles."""
from collections import defaultdict

LETTERS = 'ubcBC'

def moves(stack):
    if not stack:
        return {}
    (kind, i), *tail = stack
    tail = tuple(tail)
    if kind != 'X':
        return {kind: tail}
    if i == 0:
        return {'u': tail}
    prev = ('X', i - 1)
    return {'b': (prev, prev, ('B', i)) + tail,
            'c': (prev, ('C', i)) + tail}

def check(n):
    initial = (('X', n),)
    transitions = {}
    pending = [initial]
    inverse = {}
    while pending:
        stack = pending.pop()
        if stack in transitions:
            continue
        transitions[stack] = moves(stack)
        for a, out in transitions[stack].items():
            assert inverse.setdefault((a, out), stack) == stack
            pending.append(out)

    # Read every path from each reachable state, recording the entire
    # partial transformation of every factor, including the empty word.
    domains = defaultdict(dict)
    fibres = defaultdict(list)
    for start in transitions:
        pending = [('', start)]
        while pending:
            word, stop = pending.pop()
            assert start not in domains[word]
            domains[word][start] = stop
            fibres[start, stop].append(word)
            pending.extend((word + a, out)
                           for a, out in transitions[stop].items())
    for words in fibres.values():
        assert all(domains[w] == domains[words[0]] for w in words)
    print(f'n={n} stacks={len(transitions)} factors={len(domains)} '
          f'nonempty_transition_fibres={len(fibres)}')

if __name__ == '__main__':
    for level in range(5):
        check(level)
