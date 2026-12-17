from itertools import product
from functools import cache
from random import Random

@cache
def run(delta, head, tail, entry, w):
    """Reachable endpoint and literal output pairs; epsilon moves at either end."""
    todo = [(0, entry, '')]
    done = set()
    ans = set()
    while todo:
        i, state, out = todo.pop()
        if (i,state,out) in done:
            continue
        done.add((i,state,out))
        kind, loc = state
        if i == len(w):
            ans.add((state,out))
        if kind == 'p' and loc == len(head):
            todo.append((i,('b',''),out))
        if kind == 'b' and not loc:
            todo.append((i,('s',0),out))
        if i == len(w):
            continue
        a = w[i]
        lit = head if kind == 'p' else tail
        if kind != 'b':
            if loc < len(lit) and a == lit[loc]:
                todo.append((i+1,(kind,loc+1),out))
        elif len(loc+a) == delta:
            todo.append((i+1,('b',''),out+loc+a))
        else:
            todo.append((i+1,('b',loc+a),out))
    return ans

def check_roundtrip():
    n = 0
    branches = {'b':0,'s':0}
    for delta in range(1,5):
        for size in range(1,9):
            for ls in product('ab', repeat=size):
                for i in range(size):
                    for j in range(i+delta,size+1):
                        u,w,v = ''.join(ls[:i]), ''.join(ls[i:j]), ''.join(ls[j:])
                        h = len(u)%delta
                        e = len(w)%delta
                        y = w[len(w)-e:]
                        pre = u[:h]
                        post = (y+v)[len(y+v)-(len(y+v)%delta):]
                        entry = ('b','')
                        ext = ('b',y) if len(y+v) >= delta else ('s',len(y))
                        branches[ext[0]] += 1
                        final = ('s',len(post))
                        target = u+w+v
                        out = target[len(pre):len(target)-len(post)]
                        assert (final,out) in run(delta,pre,post,('p',0),target)
                        assert (entry,u[h:]) in run(delta,pre,post,('p',0),u)
                        assert (ext,w[:len(w)-e]) in run(delta,pre,post,entry,w)
                        assert (final,(y+v)[:len(y+v)-len(post)]) in run(delta,pre,post,ext,v)
                        for repl in ('a'*delta, ('ab'*delta)[:2*delta]):
                            assert (ext,repl) in run(delta,pre,post,entry,repl+y)
                            restored = pre+u[h:]+repl+(y+v)[:len(y+v)-len(post)]+post
                            assert restored == u+repl+y+v
                        n+=1
    return n, branches

def check_state_test():
    rng = Random(11)
    checks = 0
    for delta in range(1,5):
        for _ in range(400):
            bits = lambda n: ''.join(rng.choice('ab') for _ in range(n))
            pre, post = (bits(rng.randrange(delta)) for _ in range(2))
            w = bits(rng.randint(4*delta+1,4*delta+6))
            if rng.randrange(2):
                w = pre+w+post
            buffers = [('b',''.join(x)) for i in range(delta) for x in product('ab',repeat=i)]
            entries = buffers+[('p',i) for i in range(len(pre)+1)]
            exits = buffers+[('s',i) for i in range(len(post)+1)]
            for ent in entries:
                lhs = run(delta,pre,post,ent,w)
                h, bi = (pre[ent[1]:],'') if ent[0]=='p' else ('',ent[1])
                for ext in exits:
                    t, bo = (post[:ext[1]],'') if ext[0]=='s' else ('',ext[1])
                    mid = w[len(h):len(w)-len(t)]
                    rhs = w.startswith(h) and w.endswith(t) and mid.endswith(bo) and (len(bi+mid)-len(bo))%delta==0
                    assert rhs == any(s==ext for s,o in lhs)
                    if rhs:
                        expected = (bi+mid)[:len(bi+mid)-len(bo)]
                        assert expected and (ext,expected) in lhs
                    checks += 1
    return checks

if __name__=='__main__':
    print('roundtrip', check_roundtrip())
    run.cache_clear()
    print('state test',check_state_test())
