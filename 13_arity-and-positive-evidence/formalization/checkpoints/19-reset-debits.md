# Checkpoint 19: exact ordinary reset debits and numerical levels

A shortest plan chooses an actual minimum-weight ordinary tree at every
productive nonterminal. `ThicknessLE` takes a separate short successful
start tree using each rule. Descendant monotonicity transfers that
bound to the rule occurrence and minimum child weights can only help.
For a rule whose children have all been reset, the cost before reset is
its literal count plus the sum of the ordinary child minima. Replacing
it by its own ordinary minimum saves exactly the displayed difference
in the paper, between zero and (T).

`TreeFrame` lifts this equality to any successful tree with one such
position; it plugs a grammar tree at the same nonterminal. It does not
enforce the observation tests at intermediate stages. The ordinary
tree weight (and hence word length at a fan-out-one start) changes by
the same amount as the local weight.

The separate `Savings` counting module verifies for a list of such
debits with final remainder at most (T): zero is included; repeated
levels from zero debits count once; the original length is at most
(T) times the number of distinct levels; and the largest level not
exceeding (k<n) satisfies (k<s+T). The latter formulation handles
(k<T) without truncating a negative difference on naturals.

Next: make the actual postorder sequence and its disjoint frontier.
Connect the level estimates to that sequence. At a stage inside child
(i), the earlier sibling yields contribute at most (T) for this
ancestor, with the child's remaining contribution bounded
recursively by its height. The grammar argument is not replaced by a
bare assumption about the number of resets.

Standalone result: sixteen smoke files and 127 audited declarations;
no `sorryAx` or warning.
