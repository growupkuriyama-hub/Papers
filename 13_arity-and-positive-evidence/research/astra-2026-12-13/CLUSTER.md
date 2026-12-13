# A shorter scale for the diagonal bound

Research checkpoint. Use the node count of IMAGE.md with B=2τ, not
B of order hτ. Write b=|A|, U=floor(R/3). In the long case obtain
n=Ω(U/(Nτ)) disjoint sites in the final third, with the same label
and both phases. All have exactly the same length L in copies:
grafting a shorter at a longer would give two powers in the same
context. Replace the node by the same shortest yield, retaining
the rounded padded ends, to give the same z at all sites. Thus
|z|<bL and x=s(z)=exe. Let m=|S|!, p be the least distance between
starts, so L≤p≤U/(n−1)=O(Nτ). Extend each site on the right to p
copies, with w=z A^(p−L). Drop the last site when installing w.
For any distance d between original starts,
z A^d ≡ A^d z by installing z only at one or only at the other
end of the same interval. The two types are x. Thus w A^d ≡ A^d w.
This includes p even when its realizing pair uses the last site.

k=x^m≤e. If k=e, installing z at m disjoint sites preserves
the value of the stretch between their outer edges and shortens
it strictly, impossible for the minimal typed yield. If k is
transient, the words w^m and w^m A would commute by F and have
value k. By cancellation and a common power, k=e, impossible.
Thus k is in K.

Divide the sites in order into groups of m+2. In each ignore the
first and last. The interval from p copies before the first used
start through p copies from the last used start is inside the group,
so groups give disjoint intervals. At least half have length
O_s(U/n)=O_s(Nτ). Write d_j for internal distances. Installing w at
all m positions produces
 A^p w A^(d_1−p) w ... A^(d_{m−1}−p) w
 ≡ A^(p+Σ(d_j−p)) w^m .
Indeed A^p w^j A^(d−p) ≡ w^j A^d ≡ A^d w^j. Only nonnegative
powers occur. Thus a retained interval has, up to distribution,
a variable prefix of A's and a common suffix Z=w^m of minimum
image, with original footprint mp copies at the right end.
All edits remain independent when gaps *between intervals* are
shortened first by their covers. The variable prefixes, O_s(Nτ)
letters, are part of the gaps before Z. To compare with A^d Z,
install just the ending group. The preceding mp-copy boundary
at the first group must be left untouched on that side of the
comparison, so the variable prefix at the first group must be
accounted for in the accepting context. See the check below.

Boundary check. On the changed side the first prefix comes from
the equivalence above, so we may put it into the accepting context.
On the unchanged side it is exactly the original sequence of A's.
The same prefix is therefore available on both sides. A comparison
ending at a group uses the full interval up to its right end.
For the common exterior, keep the last group intact for editing and
reduce only before the desired 2D copies or the beginning of the
last group, whichever is earlier. When the required left cut lies
inside its variable prefix, absorb the unused prefix in the exterior.
In fact D dominates this prefix since the preceding footprint lies
before the beginning of the last group.

With these sites the same two-split argument gives
Ω(U/(Nτ))≤O_s(NP²), hence representative O_s(N⁴τ³), sample
O_s(g⁵ T³), degree eight and O_s(Γ¹¹). No improved crossing
estimate is assumed.
