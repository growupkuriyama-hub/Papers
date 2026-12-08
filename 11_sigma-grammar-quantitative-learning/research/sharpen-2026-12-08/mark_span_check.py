"""Finite combinatorial regression for the physical mark-span charging."""
from functools import cache
from itertools import product


@cache
def shapes(n):
    if n == 1:
        return ((),)
    if n < 1:
        return ()
    return tuple((t,) for t in shapes(n-1)) + tuple(
        (l,r) for ln in range(1,n-1)
        for l in shapes(ln) for r in shapes(n-1-ln))


def indexed(shape):
    parents, children = [], []
    def walk(t, parent=-1):
        j=len(parents)
        parents.append(parent)
        children.append([])
        for child in t:
            children[j].append(walk(child,j))
        return j
    walk(shape)
    return parents, children


def check(n):
    count = 0
    for shape in shapes(n):
        par, children = indexed(shape)
        for mask in range(1,1<<n):
            ismark = [bool(mask & (1<<j)) for j in range(n)]
            span = ismark[:]
            for j in range(n-1,0,-1):
                span[par[j]] |= span[j]
            active_children = [tuple(i for i in sub if span[i]) for sub in children]
            leaves = [j for j in range(n) if span[j] and not active_children[j]]
            branches = {j for j in range(n) if len(active_children[j])>1}
            for detach in product((False,True),repeat=n-1):
                own = [0 if ismark[0] else -1]
                for j in range(1,n):
                    own.append(j if ismark[j] else -1 if detach[j-1] else own[par[j]])
                owned_branches = {
                    j: [i for i in sorted(branches) if own[i]==j]
                    for j in range(n) if ismark[j]
                }
                destination = {
                    j: group[0] if group else j
                    for j,group in owned_branches.items()
                }
                assert len(set(destination.values()))==mask.bit_count()
                mark_height=0
                for leaf in leaves:
                    path=set()
                    j=leaf
                    while j>=0:
                        path.add(j)
                        j=par[j]
                    for original, charged in destination.items():
                        # An on-path owner never moves its charge into a side branch.
                        assert (original in path)==(charged in path)
                    on_path_unary = {
                        j for j in path if ismark[j] and j!=leaf and not owned_branches[j]
                    }
                    # Each event has its own original switch and branch attachments
                    # are outside selected on-path owners' regions.
                    assert all(own[j] not in on_path_unary for j in path & branches)
                    off_path_choices=[]
                    for j in path & branches:
                        child=next(i for i in active_children[j] if i not in path)
                        stack=[child]
                        while stack:
                            i=stack.pop()
                            if ismark[i]:
                                off_path_choices.append(i)
                                break
                            stack.extend(active_children[i])
                        else:
                            raise AssertionError("branch without an off-path mark")
                    assert len(set(off_path_choices))==len(off_path_choices)
                    assert set(off_path_choices).isdisjoint(on_path_unary)
                    mark_height=max(mark_height,len(on_path_unary)+len(off_path_choices))
                assert mask.bit_count() <= 2**(mark_height+1)-1
                count+=1
    print(f"n={n}, ordered unary/binary shapes={len(shapes(n))}, assignments={count}")


if __name__=="__main__":
    for n in range(1,8):
        check(n)
