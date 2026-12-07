# Step 2: finite transport attempts

`python3 -I transport.py --output transport2.csv 2-*.csv.gz`
tries minimum-cost p,q, both orderings, seven short ordered padding
variants and up to two smallest anchors per admissible x. The chosen
reset is a minimum-size proof for its map. Both the full target and
the output-fibre-removed target are checked at n=1 and n=2, sorts
0 and 1, with all cuts. Results state the first reproducible failure
or a code that passed all specified checks, not no-go for all codes.
The separate differential run compares against the baseline checker
on 24 tests. The compressed CSV is directly readable via gzip.

**CHECKED-FINITE:** 376 passes and 68 failures among 444 two-state
noncyclic signature orbits. Even five of the six non-LG minimal-signature
observers fail this bounded construction, although the baseline
already proves their exponential lower bounds. This is a useful
positive control on the distinction between a failed search and a
refuted bound.

**REFUTED: transporting W_n with any pair of noncommuting e-contexts
preserves typed substitutability.** Let f be AND, and let leaves a,b
have values 0,1, respectively. Set p=f(hole,b), q=f(b,hole), and
r=f(hole,a), and use anchor b. The first two induce identity and
do not commute; r is constant 0. Using p,q,r for u,b,c in the
word construction gives the two trees
T=q[p[p[q[b]]]] and U=r[p[r[b]]] at level one.
Put B=f(b,b), v=p[p[b]]. The same-sort factors p and q share the
application with outside qpp and plug b, because p[b]=q[b]=B.
They have distinct distributions: with outside q and plug v,
q[p[v]]=T, whereas q[q[v]] is not T (the right child of the root
has its large subtree on the opposite side) and is not U (its
output value is 1). This is the exact sort-one obstruction.
It refutes the unrestricted coding implication, not H(B), which
asserts existence of an exponential construction, not validity of
every coding. The ordinary output-fibre mechanism is not at fault.

**CHECKED-FINITE (three states):** the same search on the 4,582
noncyclic orbits of the binary/leaf signature passes for 3,460 and
fails for 1,122. Repeat using
`python3 -I transport_parallel.py --jobs 6 --output transport3-parallel.csv 3-0-1-1.csv.gz`.
Batches preserve the row order and original data-row indices.
Cyclic or LG orbits are correctly not counted as code failures.
