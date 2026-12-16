# 300 — Full weighted presentation size and rule thickness

The actual normalized grammar has weighted presentation size at most
(f+5)|G|. The proof includes old-label and private-label counts, rank,
terminal letters and variable occurrences of every written rule. It
charges each unary adapter once to an old printed letter and uses a
finite-set image bound, so duplicate compiled shapes do not increase cost.

The actual notion of rule thickness is shortest successful witness
length per rule, not a count of rule applications. Every compiled
tag is marked in the exact forward replay of an original tree that
uses its owning rule. The replay preserves the full sentence; therefore
the original bound T is not increased. Every new label has an incoming
rule, including an old label with zero head edits and a private
head-stage-zero label. The same proof applies without a unique tag
for each realized shape.

Lean 4.19 warning-as-error and nine named axiom checks passed with no
sorryAx. This completes the main quantitative grammar normalization
premises; the final fixed-cap characteristic witnesses and the
runtime composition remain distinct tasks.
