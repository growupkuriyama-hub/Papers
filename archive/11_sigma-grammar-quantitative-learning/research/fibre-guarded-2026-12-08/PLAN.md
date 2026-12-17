# Two-sided guards instead of a common mixed type

Let e=s(a) be idempotent, its entire positive fibre a^+, and assume
s(a x a)=z for every nonpure x. This holds at each loop of the triangular
matrix-unit graph, but the unguarded mixed fibre is not constant. In
particular a^N c b^M can be arbitrarily far from either end in nonzero words.

DRAFT mechanism: work first at a nonterminal admitting an accepting context
with adjacent a on both sides. In the shortest pure derivation choose
two equal-label seeds separated by at least one whole seed plus enough
letters that g >= 2, where g is their intervening gap and d the distance
between their starts. Comparing the two single replacements and the
double replacement, leave a guard at each cut rather than stripping the
full pure prefix and suffix. For short alternative omega, the proposed
base is z0=a omega a^(g-1). Its laws should be z0 a^d ~ a^d z0 and
z0 z0 ~ z0 a^d. For each heavy ancestor X containing both seeds, use the
outer guards to compare a omega_X a to its guarded seed replacement;
pad further by at most d letters each side to obtain a guarded code.
All subsequent periodicity and permutations involve only guarded factors.
For an unguarded root, mark first and last leaves and replace off-path
subtrees in their guarded contexts. Remaining work: complete proof and
bounds; check zero handling and nonzero bridge classes independently.
