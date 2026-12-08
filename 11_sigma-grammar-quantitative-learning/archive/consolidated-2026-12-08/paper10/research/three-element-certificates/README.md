# Reproducing the three-element classification

This package checks the three-element classification (the theorem labelled `prop:three` in the
TeX source), for the labelled carrier `{0,1,2}` with all three constants
named and one binary symbol. It does not assume commutativity, associativity,
or idempotence. Tables are not quotiented by relabeling.

## Verify the deposited certificates

From this directory (Python 3.8+; standard library only, do not use `-O`):

```sh
python3 verify_three.py --verify three-certificates.jsonl.gz
```

Expected result:

| First matching criterion | Tables |
|---|---:|
| Absolute conjunctive context | 18,582 |
| Proper-subset context, no absolute context | 24 |
| Cancellation number at most 3 | 837 |
| Cost ranking (additional) | 12 |
| Layered cancellation (additional) | 12 |
| Two-element affine quotient and fiber cancellation (remaining) | 216 |

All 19,683 indices must occur exactly once in order. Their nine entries are
the base-3 digits, most significant first, read row by row. Each compressed
JSON-lines record is a two-item array, `[index, certificate]`. The checker
does not use the original research scripts or trust the summary counts.
The two context witness categories imply the lower bound via the main
conjunctive-context theorem; the other four certify upper bounds and are
also checked for solvability. These sides are disjoint by the structural
theorems. In particular the solvability certificates and the implication
“solvable implies polynomial” rule out any solvable observer on the
exponential side.

## What is verified

- **Context:** The record supplies the set S, a bit mask for its proper
  nonempty subset R, and the three translations a, b, u, given by their
  value triples. The checker generates the translation monoid from the six
  basic left/right maps and the identity, verifies membership of all three,
  and checks that u(f(a(x), b(y))) belongs to S on S × S and lies in R
  exactly when both inputs lie in R. The decomposition at the lowest common
  ancestor makes this enumeration complete, up to interchanging the holes
  (the conjunction criterion is symmetric). In the proper-subset-only
  category the checker also searches all absolute candidates on the carrier
  and rejects the certificate if it finds any.
- **Cancellation:** Nonleaf values form the image D of the binary table.
  A switch state is a pair (base value, set of values after nonempty
  switches). Start with the permitted leaf switch pairs. At a binary node
  either child can be a fixed constant, and at least one switched child
  must participate in forming the switched set. Discard states containing
  their base value in their switched set: such a local switch could never
  be sensitive at the root. The checker closes these states under the
  operation, tracking the maximum hole count per state, capped at the
  forbidden threshold. At a parent the counts add, and eligibility uses
  only the states and which children contain holes. Thus replacing counts
  by their capped maxima does not miss a witness at or above the cap.
- **Rank / layer / quotient:** A ranking is a triple of ranks, checked by
  testing the jointly free positions at each input pair. For the layered
  certificate the rank-restricted closure rules also check admissible free
  positions and that fewer than four holes are possible at each rank;
  this suffices for finite cancellation in each of these certificates.
  Quotient certificates give the class map. They check compatibility,
  that the binary quotient has even parity (affineness over the
  two-element field), and that the maximum number of sensitive within-class
  switches is exactly one. The verifier repeats the upper-criterion
  searches in the order shown above to confirm the disjoint counts.
- **Solvability:** Each polynomial certificate also gives an ascending
  abelian-factor congruence chain. For each step from alpha to beta,
  close the two kinds of elementary 2-by-2 term matrices for beta pairs
  under componentwise application of f. Diagonals are already present.
  This enumerates all term-condition matrices (including repeated
  variables). A factor is abelian if equality modulo alpha in the top row
  implies equality modulo alpha in the bottom row for every such matrix.

## Regenerate and cross-check

```sh
python3 verify_three.py --generate regenerated.jsonl
python3 verify_three.py --verify regenerated.jsonl
gzip -dc three-certificates.jsonl.gz | cmp regenerated.jsonl -
node ../tcs-edit/paper10_verify_context_counts.js
```

The last command is a separate enumeration of absolute, rooted relative
two-element, and arbitrary relative two-element context counts; it does
not certify the polynomial criteria. See [verification log](three-verification.log).

A copy of the pre-TCS research draft with its experimental appendix is
available in [the archive](../../archive/pre-tcs/README.md).
