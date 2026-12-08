"""Finite checks of bounded-lag packing, modular filler, and small grammars."""

from collections import Counter, defaultdict, deque
from itertools import product
from random import Random


def packing(rng):
    checked = actual_cut = 0
    for _ in range(18000):
        h = rng.randint(8,65)
        b,c = rng.randint(2,5),rng.randint(1,7)
        children = [()]
        lengths = [1]
        for i in range(1,h+1):
            level = (i-1,) + tuple(rng.randrange(max(0,i-c),i)
                                  for _ in range(rng.randrange(1,b)))
            children.append(level)
            lengths.append(sum(lengths[j] for j in level))
        assert all(x < y <= b*x for x,y in zip(lengths,lengths[1:]))
        assert all(lengths[j+c] >= 2*lengths[j] for j in range(h+1-c))
        p = 2*lengths[rng.randrange(h)] + rng.randrange(3) - 1
        eligible = [i for i in range(h) if 2*lengths[i] <= p]
        if not eligible:
            assert p == 1
            continue
        m = eligible[-1]
        if m < h-1:
            assert p < 2*lengths[m+1] <= 2*b*lengths[m]
            actual_cut += 1
        colors = [(rng.randrange(1+(m//7)),j%c) for j in eligible]
        color = Counter(colors).most_common(1)[0][0]
        family = [i for i,t in enumerate(colors) if t==color]
        scout,*selected = family
        if not selected:
            continue
        checked += 1
        previous=0
        for j in selected:
            assert previous < lengths[j]
            previous += lengths[j]
            assert children[j+1][0] == j and children[j+1][1] > scout
        assert previous < 2*lengths[m] <= p
        rem = deque([h])
        for j in reversed(selected):
            assert rem[0] > j
            while rem[0] != j:
                rem.extendleft(reversed(children[rem.popleft()]))
            rem.popleft()
        assert sum(lengths[j] for j in rem) + previous == lengths[h]
        assert len(rem) <= (b-1)*h
    assert checked and actual_cut
    print(f"bounded-lag: {checked} nonempty packings, {actual_cut} strict period cuts")


def modular_filler(rng):
    controls = 0
    for _ in range(16000):
        q,d = rng.randint(1,12),rng.randint(1,19)
        h = rng.randint(1,22)
        vh = rng.randint(1,20)*d
        values = [vh]
        for j in range(h):
            values.append(rng.randint(values[-1]//d,4*values[-1]//d)*d)
        values.reverse()
        top = rng.randint(1,values[0]//d)*d
        cutoff = min(top, (rng.randint(1,max(1,(2*top)//d))*d))
        if cutoff <= 2*(q+1)*vh:
            continue
        selected = [vh]
        total = vh
        for v in reversed(values[:-1]):
            if v <= total:
                continue
            if 2*(total+v) >= cutoff:
                break
            selected.append(v)
            total += v
        assert 2*total<cutoff and cutoff <= 2*5**len(selected)*vh
        rem = top-total-q*vh
        assert rem > 0
        greedy = []
        for v in values:
            k,rem = divmod(rem,v)
            greedy.append(k)
        assert greedy[0]==0 and max(greedy)<=3 and rem<vh
        count = len(selected)+sum(greedy)
        controls += (count % q != 1 % q)
        correction = (1-count)%q
        pure = rem+(q-correction)*vh
        assert pure >= vh and pure % d==0
        assert (count+correction)%q == 1%q
        assert total+sum(v*k for v,k in zip(values,greedy))+correction*vh+pure == top
    assert controls > 2000
    print(f"modular filler: 16000 random inputs; {controls} wrong-count controls without reserve")


def crossed_packing():
    cases=0
    for h in range(7,45):
        for offset in range(2):
            chosen=list(range(h-3-offset,2,-2))
            if not chosen:
                continue
            queue=deque([('A',h)])
            def split():
                c,k=queue.popleft()
                assert k>0
                other='B' if c=='A' else 'A'
                queue.extendleft(((other,k-1),(c,k-1)))
            consumed=0
            for j in chosen:
                while queue[0] != ('A',j+1):
                    assert queue[0][0]=='A' and queue[0][1]>j+1
                    split()
                split()
                assert queue.popleft()==('A',j)
                assert queue[0]==('B',j)
                split()
                assert queue.popleft()==('B',j-1)
                assert queue[0]==('A',j-1)
                consumed+=3*2**(j-1)
            assert consumed+sum(2**k for _,k in queue)==2**h
            assert len(queue) <= 2*h
            cases+=1
    print(f"crossed doubling: {cases} paired-prefix packings")


def word_type(w):
    reset = w.replace('a','')
    if not reset:
        return None
    return reset[0],sum(b==c=='c' for b,c in zip(reset,reset[1:]))%2,reset[-1]


def clash(lang):
    d = defaultdict(set)
    for w in lang:
        for i in range(len(w)):
            for j in range(i+1,len(w)+1):
                d[w[i:j]].add((w[:i],w[j:]))
    seen = {}
    for w,contexts in sorted(d.items()):
        raw = word_type(w)
        for ctx in sorted(contexts):
            prev = seen.setdefault((raw,ctx),w)
            if d[prev] != contexts:
                return prev,w,ctx
    return None


def full_pairs(lang):
    pairs = set()
    for w in lang:
        r = w.replace('a','')
        pairs.update(zip(r,r[1:]))
    return len(pairs)==4


def search():
    assert word_type("c")!=word_type("cc")
    assert word_type("cc")==word_type("cccc")
    assert clash({"a"*60,"bb","bc","cb","cc"}) is None
    assert full_pairs({"a"*60,"bb","bc","cb","cc"})
    first_bad = first_good = None
    for fib,depth,exits in ((False,3,("b","c","ab","ac","ba","ca","bb","bc","cb","cc")),
                            (True,4,("b","c","bb","bc","cb","cc"))):
        count, full, good = 0,0,0
        for n in range(1,depth+1):
            for seq in product(exits, repeat=n):
                a0=a1={"a"}
                for v in seq:
                    x = {p+q for p,q in product(a1, a0 if fib else a1)} | {v}
                    a0,a1=a1,x
                count+=1
                if not full_pairs(a1):
                    continue
                full+=1
                c=clash(a1)
                if c:
                    first_bad=first_bad or (seq,c)
                else:
                    good+=1
                    first_good=first_good or seq
        print(f"{'Fibonacci' if fib else 'doubling'} candidates: {count}; all four pairs {full}; "
              f"substitutable among full-pair cases {good}")
    assert first_bad is not None
    print(f"first full-pair failure: {first_bad!r}; first success: {first_good!r}")


if __name__ == '__main__':
    rng=Random(20261208)
    packing(rng)
    modular_filler(rng)
    crossed_packing()
    search()
