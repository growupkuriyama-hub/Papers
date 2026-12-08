"""Independent bounded checks of algebra, decorated cuts and two reductions for B.
Run: python3 -I check_b.py. These are not upper-bound certificates.
"""
from itertools import product, permutations
from random import Random

rng = Random(2812026)

def mult(m, w):
    v = w[0]
    for x in w[1:]:
        v = m[v][x]
    return v

def ideals(m, x):
    a = range(len(m))
    return {x, *m[x], *(m[u][x] for u in a), *(m[m[u][x]][v] for u in a for v in a)}

def minimum(m):
    return min((ideals(m, x) for x in range(len(m))), key=len)

def fibre_commutes(m, typing, e):
    # On the finite automaton of products, find one shortest positive name.
    # Its primitive root r determines the candidate regular language r^+.
    # Search the product of the morphism automaton and that exact recognizer.
    n = len(m)
    queue = [(n, ())]
    visited = {n}
    for x, w in queue:
        if x == e:
            name = w
            break
        for i, t in enumerate(typing):
            y = t if x == n else m[x][t]
            if y not in visited:
                visited.add(y)
                queue.append((y, w + (i,)))
    else:
        raise AssertionError("non-surjective typing")
    p = next(j for j in range(1, len(name)+1)
             if len(name)%j == 0 and name == name[:j]*(len(name)//j))
    r = name[:p]
    queue = [(n, 0)]
    visited = set(queue)
    for x, j in queue:
        if x == e and j != 0:
            return False
        for i, t in enumerate(typing):
            y = t if x == n else m[x][t]
            k = (j+1)%p if j >= 0 and r[j] == i else -1
            if (y, k) not in visited:
                visited.add((y, k))
                queue.append((y, k))
    return True

def semigroups():
    examined = accepted = rejected = nongroup = 0
    for n in (1, 2, 3):
        a = range(n)
        for flat in product(a, repeat=n*n):
            m = tuple(flat[i*n:(i+1)*n] for i in a)
            if any(m[m[x][y]][z] != m[x][m[y][z]] for x,y,z in product(a, repeat=3)):
                continue
            K = minimum(m)
            one = next((e for e in K if all(m[e][x] == x == m[x][e] for x in K)
                        and all(any(m[x][y] == e == m[y][x] for y in K) for x in K)), None)
            if one is None:
                nongroup += 1
                continue
            Es = [e for e in a if m[e][e] == e and e not in K]
            for typing in product(a, repeat=3):
                reached = set(typing)
                while True:
                    larger = reached | {m[x][y] for x in reached for y in reached}
                    if larger == reached:
                        break
                    reached = larger
                if len(reached) < n:
                    continue
                examined += 1
                if not all(fibre_commutes(m, typing, e) for e in Es):
                    rejected += 1
                    continue
                accepted += 1
                assert all(m[x][one] == m[one][x] for x in a)
                assert all(m[m[x][y]][one] == m[m[x][one]][m[y][one]]
                           for x,y in product(a, repeat=2))
                for e in Es:
                    local = {m[m[e][x]][e] for x in a}
                    nonunits = {x for x in local if not any(m[x][y] == e == m[y][x] for y in local)}
                    assert K <= nonunits
                    assert all(m[x][x] != x for x in nonunits-K)
                    power = {e}
                    for _ in range(n+1):
                        power = {m[x][y] for x in power for y in nonunits}
                    assert power <= K
    assert rejected and accepted and nongroup
    print(f"algebra: {examined} onto typings, {accepted} satisfying F, "
          f"{rejected} negative controls; {nongroup} nongroup minima skipped")

def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))

def ratios():
    group = list(permutations(range(3)))
    one = tuple(range(3))
    inv = lambda x: tuple(x.index(i) for i in range(3))
    for _ in range(500):
        u = rng.choices(group, k=len(group))
        v = rng.choices(group, k=len(group))
        fixed = rng.choices(group, k=len(group))
        A = B = one
        seen = {one: 0}
        for j, (x, y, z) in enumerate(zip(u, v, fixed), 1):
            A = compose(A, compose(x, z))
            B = compose(B, compose(y, z))
            rho = compose(B, inv(A))
            if rho in seen:
                lo = seen[rho]
                new = u[:lo] + v[lo:j] + u[j:]
                def sandwich(w):
                    ans = one
                    for g, f in zip(w, fixed):
                        ans = compose(ans, compose(g, f))
                    return ans
                assert sandwich(u) == sandwich(new)
                break
            seen[rho] = j
        else:
            raise AssertionError("pigeonhole failed")
    print("nonabelian group-prefix shortening: 500 protected-gap tests")

def cuts():
    # The family is just an arithmetic test of guarded-code splice records.
    # Give codes nonuniform literal lengths; identical start/end records
    # cannot slice an untouched suffix into movable pieces.
    counts = [0, 0]
    for _ in range(500):
        m = rng.randrange(6, 11)
        ls = [rng.randrange(1, 8) for _ in range(m)]
        code = [chr(65+i)*ls[i] for i in range(m)]
        p = rng.sample(range(m), m)
        q = p.copy()
        j = rng.randrange(1, m-2)
        k = rng.randrange(j+1, m-1)
        q[j:k] = rng.sample(q[j:k], k-j)
        left_end = sum(ls[x] for x in p[:j])-rng.randrange(ls[p[j-1]])
        right_end = sum(ls[x] for x in p[:k])+rng.randrange(ls[p[k]])
        word1 = "X"+"".join(code[i] for i in p)+"YZ"
        word2 = "X"+"".join(code[i] for i in q)+"YZ"
        left_end += 1
        right_end += 1
        assert word1[:left_end]+word2[left_end:right_end]+word1[right_end:] == word2
        if j+1 < k:
            r = q.copy()
            r[j], r[k-1] = r[k-1], r[j]
            assert sum(2**x for x in p[j:k]) == sum(2**x for x in r[j:k])
            counts[0] += 1
        counts[1] += 1
    print(f"movable code boundary/offset and protected context: {counts[1]} splices; "
          f"{counts[0]} subset-value equalities")

if __name__ == "__main__":
    semigroups()
    ratios()
    cuts()
