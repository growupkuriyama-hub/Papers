# Fresh audit of the stage-2 cyclic upper and affine lower

Scope: checkpoint `58fb6a4c065fbbf06d61568230ba1772a7b61282`,
Paper 11, in the monadic (parameter bound one), fixed operand-bound
setting. This reader did not write the stage-2 arguments. This is a
separate internal model-based mathematical audit, **not** a review by
a human or external group. No finite test was substituted for a proof.

## Disposition

No blocking gap in the audited *final* cyclic proof or in the
all-affine lower classification was found. This includes the cyclic
upper with a unary flip and two reset colours, and the high-rank affine
lower in which the combining symbol itself supplies the reset. The
threshold repair to stage 2 is necessary and is already present at
the pinned checkpoint. These findings do not close the arbitrary
nonaffine lower side, and in particular say nothing asymptotic about
the exactly-two-leaf AND/OR case.

I recommend preserving the following arguments in the short version,
rather than replacing them by a statement that a diagram or the finite
checks make the cases clear.

## Cyclic upper: decisive checks

1. **Normalization and size.** A rule can be split into rank-zero or
   rank-one subexpression rules, combining two rank-one contexts by
   composition when the formal parameter survives, or combining
   branches at one terminal. There is only one formal parameter, so
   the pure subderivation has binary zero-cost concatenation,
   unit steps, and terminal/identity leaves. The normalized maximum
   operand arity is fixed, not necessarily the original grammar's
   bound; the original nonterminal languages are unchanged. Sizes
   of least auxiliary yields are bounded by the old rule cost plus
   the sum of the ordinary minima of its participating operands.
   Count the one terminal owned at each normalized rule. Use the
   original presentation for the final sample theorem.

2. **Parity exceptions, seed widths, and the stopping repair.**
   Minimize pure size first, then derivation size, for the requested
   permutation type. No path repeats a label/residue pair;
   two occurrences with that pair have the same width. A heavy
   occurrence with a short pure yield must use the *other* residue
   in the flip case, so two incomparable such occurrences could be
   shortened together. The exceptional occurrences therefore lie
   on one path. Along with it, remove the paths to each first seed
   occurrence under the triple (nonterminal, pure residue, absolute
   start residue). The components are full subtrees, their number
   polynomial; every seed in a surviving component has a disjoint
   earlier seed of identical triple. With a threshold larger than the
   length bound for a subtree with at most the number of seed colours,
   the last maximum-length-path node exceeding the threshold has
   both children below it and at most twice its length plus one.
   It still has more seeds than colours. Stopping instead when the
   heavier child has few *seeds* does not justify the same assertion
   about its shorter sibling. This is a real issue in the old
   strategy, but not in the repaired length-threshold argument.

3. **Supported reductions.** Both equal-colour pairs give supported
   commutations, at short internal distance D0 and possibly long
   external distance E. In Euclidean subtraction for p < q, the q
   relation supplies the common nonempty distribution after adding
   the common left prefix; taking the difference preserves permutation
   residue, so removing the prefix does not cancel across different
   reset colours. The short *commutation* distance d = gcd(D0,E)
   is not the *square* exponent D0. Later, for the common-reset guard
   comparison, the shared left d-block may be cancelled only if
   positive; positive cancellation length implies no initial padding
   (by minimality of the padding), so the original accepted
   derivation still supplies support. When initial padding was
   needed, its leading common exponent is zero and no such
   cancellation occurs. The remaining exponent identity is
   (L+s')+(R+s-g)+D0 = (L+m+R)+s+s', since g=D0-m.

4. **The expensive gap is a number, not part of the counted trees.**
   Hanging operands along the paths to the external seed and the
   chosen component occupy pure intervals. The middle ones remain
   in the single reference derivation, while off-interval choices
   can be replaced by ordinary short yields. Thus the huge gap
   contributes to the numeric reference, not to its outside
   context or ground plug. The quotient in the first greedy filling
   step is polynomial because the selected component has largest
   size among polynomially many components, and the reference is
   at most the original pure length plus that component length.
   The later quotients are polynomial by the path-size recurrence;
   the final literal residue has polynomial length. Permuting the
   superincreasing codes retains acceptance by the value/reference
   congruence, and a finite period among multiples of d preserves the
   requested permutation type when shortening the pure word.

5. **Splice for a genuine tree grammar.** Mark one spine node per
   selected code instance; take a derivation subtree owning a
   constant fraction between two bounds on the marks. Its
   footprint is one rooted subtree minus at most one retained
   ground plug. The designated-spine interval is half-open;
   the record must distinguish ground, on-spine, and off-spine
   holes. Use the same nonterminal, depths, and exact endpoint
   intra-code locations. For an off-spine hole, record its
   piece and local address, not merely depth or type; the two
   retained plug subtrees are then literally identical.
   Equal records permit substituting derivations without
   changing a hidden sibling tree or mixing two different
   partial code instances. The altered multiplicity vector is
   the difference of the two interior contiguous blocks. Their
   value sums are below the period, so congruence and
   superincreasing subset-sum uniqueness force the same set
   of named instances. The block count remains valid even if
   two differently named code instances have the same syntax.
   These points are essential to derive a logarithmic number
   of selected codes from the polynomial record space.

6. **Representatives rather than derivation minima.** A finite
   distributional period can give a short pure representative
   which need not be a yield of the original nonterminal.
   To obtain reset representatives, shorten the actual
   first-reset path as far as possible using repeated
   (nonterminal, constant map) pairs, then substitute short
   same-distribution pure representatives for the preceding
   permutation factors. Other branches are immaterial to the
   reset map, so first take genuine least yields there to
   retain membership and then use distribution congruence.
   On ground derivations the influential ground child is unique
   up to stopping at the first constant source; use the same
   principle with nonterminal/state pairs. This proves the
   claimed representative thickness and the *existence* of
   small characteristic sets and semantic locks. It does not
   claim all locks small, or a small raw typed-thickness bound
   on general presentations.

## Affine lower: role and type checks

The case split is exhaustive on the stated affine domain. A positive
one-hole slice of an affine terminal is a permutation in an essential
slot and constant in a dummy slot. If there is no positive constant
frame, the positive translation semigroup is a group (or empty);
if there are no positive permutations it is a band of constants
with singleton local groups. Thus non-LG requires both types.
One-essential branching terminals use direct projection. If a
terminal with at least two essential slots is accompanied by an
actual positive constant terminal, the two-symbol construction
applies; if not, a non-LG constant frame must be in a dummy slot,
whose terminal itself supplies the one-essential or same-symbol
case. If every branching terminal is constant, the established
noncyclic condition requires two distinct unary permutation symbols;
the synchronized run code applies. These are native cases and do
not import an alias or an arbitrary padded-minor transfer.

I checked the four support classes for the delicate same-symbol code:

- **Ground roles.** A fixed sibling containing the terminal maximal
  marker cannot be a tag. At the final tagged node its continuation
  is the bare anchor instead: an essential turn then retains D
  and exactly t-2 maximal tags; a dummy turn retains D and t-1.
  These are not continuing frames. At a whole-tag turn, identifying
  the child position of the retained continuation and reading its
  suffix backwards fixes the relevant tagged phase. In particular
  a missing tag cannot be chosen across competing incoming reset
  and tagged labels. Ground applications therefore agree on the role
  of their hole, with fixed off-spine completion.

- **Pure and mixed rank-one.** Length at least two cannot occur
  both as a pure spine path and within a tag: its regular tag
  levels descend by one, forbidden in the phase list; the
  only possible step at a tag atom has predecessor Q0, never a
  phase tag. Empty and one-step pure paths use acyclicity and
  one-edge rigidity. A mixed pure/side comparison can share a
  spine plug only at D=a. A nonempty pure operand with that
  endpoint ends in the maximal-tag frame, and that frame forces
  the terminal a everywhere it occurs. This is why its full
  plug set is singleton, not just its plug in the compared cut.

- **The last-turn exception.** When t=2 and D=a, an essential
  turn at the terminal marker has all fixed siblings a. It
  shares syntax with an essential one-edge atom frame at B.
  Its plug set now contains both the literal a and the entire
  maximal tag. It is incorrect to call it singleton. The
  two essential orientations have *identical* full distributions,
  because both are permitted at the marker and both at the
  atom. A longer factor cannot also use this frame with one
  endpoint in the atom and the other in the spine/tag-turn
  region: continuing after the atom is impossible; preceding
  the atom inside a tag uses a Q0 sibling instead of a phase
  tag. A longer comparison at the actual last turn cannot cut
  out the whole maximal tag as a proper subobject after
  entering it; that tag has no equal proper subtree.

- **Off-spine first mark.** When the fixed completion is a tag,
  the same literal leaf may be reached at different depths via
  dummy pads. Do not deduce equal depth from an a plug. Instead
  isolate its terminal frame: all essential siblings Q_i force
  a singleton dummy pad, and a terminal atom frame has the
  recorded mirror/phase exceptions only. An isolated essential
  frame with a Q_i sibling can share a Q_i plug only at the
  corresponding level of that fixed tag. At a rank-one
  comparison inside B, the essential and dummy directions
  cannot be equal typed; the permitted dummy orientations are
  exactly the reset orientations and the exceptional essential
  orientations are the interchangeable pair just described.

The two-symbol construction has a simpler version of the same
check: admitting all *same-type* reset directions makes the atom
mirrors agree globally; for the padded affine constructor an
exceptional reset-atom plug cannot compete with a new affine-side
cut at that atom, because the latter contributes a different
terminal within the already fixed completion. Projection uses
dense homogeneous r-ary tags and allows every inactive direction
of its reset phase; the inactive/active distinction is by
constant/permutation type, not by the value of the common plug.

Finally only whole macros need be neutral: the doubled odd-offset
tagged phases compose to the identity, and the final marker also
has identity as a whole. The reset-free fibre is distinguished
from the reset fibre on the actual anchor. Keeping the competitor
and applying output-fibre exclusion is necessary for the
learner-wide statement. Ordinary subtree DAG size is bounded
below by the number of distinct-length proper spine suffixes;
it is not inferred merely from expanded tree size.

## Reader-facing edits before review

- Preserve the typed comparison throughout: the same-symbol full
  language is only claimed *typed* substitutable. Do not state a
  universal sorting or height argument for arbitrary fixed siblings.
- Introduce three separate names for the internal seed distance,
  the gcd commutation step, and the possible distribution period.
  The upper proof otherwise looks as if it assumes a period for
  every reset.
- A short case table should refer explicitly to the prior
  bidirectional parser/one-edge rigidity and to the clause
  controlling incoming tagged labels. A passing level-two check
  is not a replacement for these parser properties.
- Cite the earlier isolated-letter permutation-counting strategy,
  but retain the new guard and off-spine certificate explicitly;
  neither invokes that earlier unpublished theorem as a black box.
