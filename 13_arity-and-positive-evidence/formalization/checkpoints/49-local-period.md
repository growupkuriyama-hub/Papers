# 49. Lemma 5.6: exact finite local-period bound

Only Paper 13's Lean formalization was changed.

- A CopyChange restricts both endpoints of an actual WindowChange
  to the original copy grid. Enlarging its containing window does
  not change the changed word or its image rank.
- Each window contains an unchanged aligned copy. min_rank and
  max_window_rank construct attained minima and an attained finite
  maximum, with image rank at most that of the idempotent type of A.
- window_counts uses the actual same-label site selection and a
  witnessed small-window change to build the common guarded word.
  Its lower and upper site counts are incompatible under the
  proposed lower bound on ranks in the large window. window_drop
  proves this with a uniform integer multiplier chosen at the
  largest value of the manuscript's length-budget recurrence.
- local_period_bound combines strict descent with the exact
  finite count of image ranks at most i(s(A)). No geometric
  decrease or existential choice is left as a premise.
- local_period_cutoff applies the same proof to R=min(ν,ρ_L(A)),
  leaving any remaining copies in the unchanged exterior.
  The bound is 2·(C·N²·P²)^ℓ with explicit C depending only
  on the semigroup size, A, and ℓ. It works for a noninitial
  subtree certified by its actual reaching context.

Next: Lemma 5.7 (inside-ideal width), including the absorbed
idempotent of the alternating replacements, a homogeneous
cut chain, and actual simultaneous shortening with the same
test. Then 5.8 and the remaining one-hole completion step.
