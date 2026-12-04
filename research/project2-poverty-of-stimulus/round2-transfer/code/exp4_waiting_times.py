"""Exp 4: how long until a SOUND positive-data learner has evidence for complex subjects?

Position-dependent usage (same language F+PUT, different probabilities by position):
  subject NP complex with prob ps, object/complement NP complex with prob po.
Events per sentence (top-level S only, no coordination, for clarity):
  E_init : a complex NP appears in sentence-initial subject position
  E_fin  : a complex NP appears sentence-finally (object of see, end of sentence)
  E_two  : a complex NP appears as the first object of 'put NP in NP' (two-sided position)
  E_dir  : a question with a complex subject (rate = q_share * ps), the direct evidence
Sound learners (Theorem A / A2', Prop. T): edge-only learner needs E_init and E_fin;
two-sided learner needs E_two; direct learner needs E_dir.
Report mean waiting times (in sentences) over 2000 runs, seed 20261204, and the analytic
values 1/rho for comparison.
"""
import random
import statistics


def run(ps, po, put_share, q_share, rng, cap=10 ** 6):
    t = 0
    seen = {'init': None, 'fin': None, 'two': None, 'dir': None}
    while t < cap and (seen['init'] is None or seen['fin'] is None or seen['two'] is None or seen['dir'] is None):
        t += 1
        is_q = rng.random() < q_share
        subj_complex = rng.random() < ps
        if is_q:
            if subj_complex and seen['dir'] is None:
                seen['dir'] = t
            continue
        if subj_complex and seen['init'] is None:
            seen['init'] = t
        r = rng.random()
        if r < put_share:            # put NP in NP
            if rng.random() < po and seen['two'] is None:
                seen['two'] = t
        elif r < put_share + 0.45:   # see NP (sentence-final object)
            if rng.random() < po and seen['fin'] is None:
                seen['fin'] = t
    return seen


def main():
    rng = random.Random(20261204)
    q_share = 0.3
    print("ps    po    put  | mean wait: edge(init&fin)  two-sided   direct(question) | analytic 1/rho: init  fin  two  dir")
    for ps in [0.01, 0.003]:
        for po in [0.2, 0.05]:
            for put in [0.1, 0.02]:
                W = {'edge': [], 'two': [], 'dir': []}
                for _ in range(2000):
                    s = run(ps, po, put, q_share, rng)
                    W['edge'].append(max(s['init'], s['fin']))
                    W['two'].append(s['two'])
                    W['dir'].append(s['dir'])
                rho_init = (1 - q_share) * ps
                rho_fin = (1 - q_share) * 0.45 * po
                rho_two = (1 - q_share) * put * po
                rho_dir = q_share * ps
                print(f"{ps:<5} {po:<5} {put:<4} | {statistics.mean(W['edge']):10.0f} {statistics.mean(W['two']):12.0f} "
                      f"{statistics.mean(W['dir']):14.0f}     | {1 / rho_init:8.0f} {1 / rho_fin:5.0f} {1 / rho_two:5.0f} {1 / rho_dir:6.0f}")


if __name__ == '__main__':
    main()
