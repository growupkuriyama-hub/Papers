# Exactly two leaves, AND/OR: a rank-one expanded-evidence lower bound

**PROVED.** Let the signature consist of one binary terminal \(f\)
whose two-state interpretation is AND and two leaves \(a,b\) with
values \(1,0\), respectively. At parameter bound one and any fixed
rule-arity bound at least two, there are finite targets \(L_n\) with
\(O(n^2)\) rules of constant cost and ordinary thickness \(O(n)\) whose
characteristic samples and semantic locking sequences must contain a
tree of at least \(2^n\) expanded nodes. The quantification is over
set-driven operators with characteristic samples throughout the class
and text learners identifying the class, respectively. The same holds
for OR by exchanging the Boolean values. This proves failure of a
polynomial **expanded** evidence bound in the previously open two-leaf
AND/OR case. It does not give the stronger requested subtree-DAG lower
bound for this case.

## A partial bottom-up evaluation

Choose the least \(H\ge1\) for which \(2^{H-1}\ge n\).
Let the states be \(E_{h,r}\) for \(0\le h\le H-1\) and
\(0\le r\le2^h\), a state \(T\), and active states \(C_0,\ldots,C_n\).
Leaves evaluate to \(E_{0,0}\) and \(E_{0,1}\) for \(a,b\). The partial
interpretation of \(f\) has the following transitions and no others:
\[
\begin{array}{lll}
E_{h,r},E_{h,s}\ \longmapsto\ E_{h+1,r+s}
& (h<H-1);\\
E_{H-1,0},E_{H-1,0}\ \longmapsto\ T;\\
E_{H-1,i},E_{H-1,i}\ \longmapsto\ C_{i-1}
& (1\le i\le n);\\
T,T\ \longmapsto\ C_0;\\
C_j,C_j\ \longmapsto\ C_{j+1}
& (0\le j<n).
\end{array}
\]
The target is the fibre of \(C_n\) for this **syntactic** partial
evaluation, not a fibre of the given AND observer. The state languages
of the \(E_{h,r}\) are exactly the perfect trees of height \(h\) with
\(r\) occurrences of \(b\). The second transition gives \(T\) a unique
all-good tree. The \(i\)-th equality test at the next boundary gives
\(C_{i-1}\) a family of short reset trees of height \(H\), each with both
children containing \(i\) bad leaves. Within each such family
all leaf placements in each child are independently allowed.
It matters that both children have the **same** count, not merely
that their sum has a prescribed value: a fixed sibling determines
the allowable count of the other child at the boundary.

The transitions can be read as a regular tree grammar and hence
as an admissible rank-one-bound presentation. There are
\(\sum_{h=0}^{H-2}(2^h+1)^2+2n+O(1)=O(n^2)\) rules of cost one,
including the two nullary rules. All auxiliary representatives are
\(O(2^H)=O(n)\). Every \(C_j\) for \(0\le j<n\) has a representative
of height \(H\) from the reset rule, independently of the other
equal-state transitions. For \(C_n\), combine two shortest witnesses
for \(C_{n-1}\). Thus the ordinary thickness is \(O(n)\).
Everything is productive; unnecessary unreachable states can be
discarded. Finiteness follows because every non-nullary transition
increases the state in a fixed order: first increasing auxiliary
height, then \(T\), then increasing active index.

## All-level substitutability in sorts zero and one

A physical frame consists of \(f\), a fixed syntactic sibling and
a hole direction. If the sibling has undefined state, its partial
action is nowhere defined. Otherwise the action depends only on the
sibling state; both directions have the same action. An auxiliary
sibling \(E_{h,r}\), \(h<H-1\), gives an injective translation on the
whole \(h\)-th level:
\[
       E_{h,s}\longmapsto E_{h+1,s+r}
       \quad (0\le s\le 2^h).
\]
Call these the inner auxiliary frames. Every other frame has at most
one input state in its domain. This follows immediately from the
equality tests at height \(H-1\), the single \(T,T\) rule, and the
active equality rules. Thus every frame is partial injective, and
every context induces a partial injective map as a composition of
frames. Say that two maps have the same partial action when they have
identical domains and agree there.

Ground substitutability holds without any use of observer types. If
\(K[t]\) and \(K[t']\) are accepted, their plug states must agree by
injectivity of \(K\), since their output state is the same \(C_n\). A
plug state determines acceptance under any further outer context.

For the one-hole sort, suppose \(K[Z[t]]\) and \(K[Z'[t]]\) are both
accepted. The state of \(t\) is defined, and the two operands have a
common transition \(p\mapsto q\), since \(K\) is injective. If one
operand is empty then \(p=q\); the strict state order shows the other
is also empty. Every context containing any non-inner frame has
singleton domain whenever it is defined: a composition of partial
injections factors through the singleton domain of that frame.
Its output then lies among \(T,C_0,\ldots,C_n\), where no further
frame returns to an \(E\)-state. In contrast, a nonempty composition
of inner auxiliary frames outputs an \(E\)-state. Hence if either
operand contains a non-inner frame both do, and the shared transition
forces identical singleton partial actions.

Finally, if both operands are nonempty compositions of inner
auxiliary frames, a defined occurrence must follow consecutive heights.
Its domain is the entire starting level \(h\) and its effect adds
the sum of the bad-leaf counts in the fixed siblings. There is no
further count restriction, since the sum automatically lies in the
permitted range after each equal-height application. A common
transition therefore forces the same starting and ending heights and
the same added count. The two context actions coincide. Contexts with
identical partial actions are accepted under exactly the same
environments \((K,t)\). This proves untyped substitutability at both
sorts, which implies canonical substitutability for AND. It covers
all actual off-spine cuts as well, since the partial maps are defined
from arbitrary frames, not just frames in a selected parse.

## Fibre and evidence

The only all-good tree in \(C_0\) is \(f(P_H(a),P_H(a))=P_{H+1}(a)\).
For \(j>0\), the shortcut family of \(C_j\), if present, has bad leaves.
Thus the only all-good member of \(C_j\) is \(P_{H+1+j}(a)\) by
induction on the equal-active-state rule. There are also bad trees
in \(C_n\), by starting from any reset choice and applying the active
rules. Removing the good fibre preserves typed substitutability by
output-fibre exclusion: in a common accepting environment, two
equal-typed operands give the same output type in every environment.
The grammar for the restricted target is obtained by finite
refinement with the original two-state observer and selection of
the start's bad copy. No signature extension is used.

Output-fibre exclusion forces the unique good member
\(P_{H+1+n}(a)\), of size \(2^{H+n+2}-1\), into the requested evidence.
Its ordinary subtree DAG is linear in \(H+n\); this is why the
subtree-DAG aspect of T2 remains open.

## Why two tempting DAG upgrades fail, and what remains valid

**PROVED (good combs alone).** Fix a height \(J\ge2\), let
\(D=P_J(a)\), and let \(M_m\) consist of all orientations of a
spine of length \(m\), with fixed side leaf \(a\) at every phase,
ending in \(D\). The two sorts are untyped substitutable in
\(M_m\), and every tree in \(M_m\) has at least \(m+1\) distinct
subtrees (the spine suffixes have strictly different heights).
This is a geometric fact, **not** a lower bound relative to
ordinary thickness of a grammar. Here is the argument.

Only spine suffixes contain \(D\). A shared ground cut into a
tag has fixed filler \(a\): at a tag turn the retained sibling
contains \(D\), whereas every forward spine sibling is \(a\).
An entry into the interior of \(D\) is identified after
the \(m\) spine steps. The anchor is fixed and perfect.
At a shared spine mark, the two completed suffixes may have
different orientations, but have the same suffix length,
and that length specifies all allowed external spine
environments independent of orientation. This proves
ground substitutability.

A pure spine factor has only \(a\) as its fixed siblings.
A path of at least two such frames cannot occur wholly inside
a perfect tree (successive fixed sibling heights there
decrease by one). A first entry into \(D\) has fixed sibling
of height \(J-1>0\), and a turn into a tag leaves a sibling
containing \(D\), so neither is a pure factor. Thus a pure
factor of at least two steps is used only on the spine;
pure one-step mirrors are equal in all applications, including
inside \(D\) because the only internal plug with leaf sibling
is \(a\). Two pure operands with a shared spine application
have the same length, determined by the prefix length and
the length of the common suffix. Their orientation choices
are independent, so both distributions are equal.

Any factor turning into a tag has singleton plug \(a\) in
every application: it retains a fixed subtree containing
\(D\), and that sibling can occur on a path only at a turn.
A factor starting at a proper spine suffix and entering
\(D\) strictly below its root has a run of leaf siblings
followed by the larger entry sibling at \(D\). That height
increase excludes perfect-region occurrences; there is no
tag turn in it. In all its applications the plug is the
perfect subtree prescribed by the last sibling. These
singleton-plug comparisons reduce to ground
substitutability of the completed subtrees. A pure endpoint
cannot share a plug with an off-spine endpoint, since
only the former contains \(D\).

If the first mark is in a perfect region (including the
anchor root), a common plug fixes path depth. At positive
depth its sibling heights decrease by one and the last
sibling is the plug. No factor of length at least two
from a perfect region can be a pure factor, a tag turn,
or a spine-to-interior anchor entry (respectively the
equal heights, the fixed \(D\), or the height increase just
discussed would be required). Singleton perfect plugs and
ground substitutability give the result. At depth one the
only exception is the leaf-sibling case already handled by
the pure mirrors. Empty factors are identical, and a
nonempty factor cannot share a plug at an empty application:
the size strictly increases, while every tree in the target
has exactly the same size.
This completes the two-sort check.

**REFUTED (unrestricted union with the bad fibre).** For \(m\ge1\)
adjoining *all* output-zero trees to \(M_m\) destroys typed
substitutability, even in sort zero. Take a good tree \(u\)
in \(M_m\) and another good tree \(v\) outside it. They have
the same type and share the accepting context \(f(\Box,b)\)
under the enlarged target, but the identity context accepts
only \(u\). In general, two individually substitutable
families on different output fibres cannot be united merely
because a shared typed application lies in one fibre:
its existence forces equality of the *entire* distributions,
including in the other fibre. Thus the earlier idea of giving
each context nonterminal a bad constant shortcut and adding
all bad trees is invalid. The expanded-evidence construction
above instead adds only resets whose syntactic parser state
is kept compatible with every shared application.

**PROVED (singleton obstruction).** A singleton \(\{t\}\) with
\(t\) all-good is substitutable in the one-hole sort only if \(t\)
is perfect. If \(t\) is not perfect, take its deepest nonperfect
node. Its children are perfect \(P_i(a),P_j(a)\), \(i<j\),
in some order. The one-frame operands with fixed sibling
\(P_i(a)\) and opposite hole directions share the application
with plug \(P_i(a)\) at an occurrence of \(P_{i+1}(a)\) inside
the larger child. They have equal observer type. At the chosen
irregular node, with plug \(P_j(a)\), only one orientation
is accepted: the other changes the unique tree. Conversely
in a perfect singleton every shared ground cut determines a
unique subtree, a shared one-hole application fixes depth,
the fixed siblings are perfect of consecutively decreasing
heights, and mirroring those frames at the common plug
does not change any accepted completion. Thus perfect singletons
pass both sorts but have only linearly many distinct subtrees
in their height.
