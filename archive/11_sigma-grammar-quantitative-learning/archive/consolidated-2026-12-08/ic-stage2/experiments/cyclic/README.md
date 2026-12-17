# Stage 2 cyclic upper-bound adversarial search

## PROVED and REFUTED (restricted construction only)

The all-parameter result in [uniform_no_go.md](uniform_no_go.md) rules
out a natural unary compressed witness, not T2: the uniform recursion
with one pure seed, a padded binary concatenation, and a bracket
reset \(R V_{i-1} S\) necessarily fails typed substitutability by
level four, for arbitrary nonnegative padding, either sole unary
permutation, and either reset colours, even allowing \(R=S\).
The certificate explicitly identifies the shared and distinguishing
environments; the bounded companion tested 648 parameter settings.
The note also proves that in a finite target, distinct pure powers
of the same type cannot share an environment. Thus shortening those
rank-one representatives genuinely requires a length bound for the
unique represented pure power.

## CHECKED-FINITE: three attacks

Each test used both observer variants (sole unary permutation identity
or flip), constants of both colours as allowed by its family, and
positive ground targets formed by plugging a leaf. At each tested level
with both output fibres, the test exhausts every ground and one-hole
decomposition of every member. For full passed languages it rechecks
both single-fibre competitors separately, and records the exact
shortest globally distribution-equivalent representative of each
root-context type. No finite result is an asymptotic evidence theorem.

| Attack | Level-2 schemes examined | Both fibres at level 2 | Typed pass at 2 | Follow-up |
| --- | ---: | ---: | ---: | --- |
| Unary uniform two-branch recursions, all sampled small paddings, five reset forms | 2,592 | 1,680 | 392 | All 392 still have both fibres at level 3; all fail (124 sort 0, 268 sort 1). |
| Constant binary left/right reset frames, same family of recursions, all sampled small paddings | 6,480 | 4,188 | 0 | At level 2, 864 fail sort 0 and 3,324 fail sort 1 (first diagnosed violation only). |
| Alternating rank-one roles, optional syntax-distinct reset tags, seeded sampling | 512 | 493 | 181 | All 181 still have both fibres at level 3; all fail (19 sort 0, 162 sort 1). |

The parameters counted as *schemes* can produce identical languages
(e.g. before their recursive branch differs). The unary/branch scripts
test levels 1 and 2 independently, then advance only the level-2
two-fibre passes. Likewise the alternating-role script advances only
level-2 passes. The search deliberately omits branches with just one
output type, since those cannot give this output-fibre lower bound.
It does not test every grammar with two kinds of nonterminal.

The strongest uniform sampled unary level-2 gap has
\(V_0=a^2\), \(V_i=a^2 V_{i-1}a^2 V_{i-1}a^2\cup r_1V_{i-1}r_0\),
and leaf value zero under \(a=\mathrm{id}\). Its rare-fibre member
has size 27 and its shortest tree size 7; the rank-one neutral
representative has size 26. It fails at level 3. The largest
alternating-role level-2 gap is 40 versus 6 expanded nodes and
also fails at 3. These are preliminary finite distances, not validating
an exponential recurrence inside the target class.

### Run

From this directory:

    python3 -I cyclic_search.py unary
    python3 -I cyclic_search.py branch
    python3 -I two_role.py
    python3 -I verify_uniform.py

The first two runs first validate a positive control: the naive stage-1
raw-thickness witness must fail in sort zero at level two. The relevant
output is saved in the four log files. Output reports the shortest
ground witness and context-only thickness separately (the latter does
not include the final rank-zero start or fixed auxiliary rules).
The checker counts syntactically distinct environments, which are
faithful as functions on the full signature for these observers.
For any two proposed pairs of outer context and ground plug, choose
a length M greater than their total sizes and insert the single
one-hole test context consisting of M unary a's, one chosen reset
frame, and another M unary a's. The fixed siblings of the test frame,
if present, are leaves. The inserted reset node is the unique reset
node with M consecutive a's above and M consecutive a's below along
the designated child: original reset occurrences above the insertion
lack the former and those below lack the latter. The node identifies
both its surrounding test-context addresses and hence the original
outer context and plug. Distinct descriptions therefore give
different application functions. Ground contexts are faithful by
a sufficiently long unary plug (its insertion address is recovered
from the end of the unique long run, whose length and inserted
shape are fixed). The
scripts do not examine SLP-compressed evidence or learner time.

## Remaining status

Cyclic rank-one upper bound: **CONJECTURE**, not falsified. The bounded
search and uniform no-go do not exclude a different infinite family.
The most promising next adversarial distinction is a proof invariant
that handles nonuniform role systems and allows constant side branches
with rich, nonfixed ground plugs; these experiments keep those plugs
fixed. On the positive-bound side, pure-rigidity limits which
distributional representative arguments are possible for finite
languages.
