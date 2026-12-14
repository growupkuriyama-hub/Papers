# Checkpoint 194: proposition 2.8 on the actual procedures

Manuscript source: `86e202a2`, Proposition 2.8 (`prop:sharper`).

- (a) `P13.MainEvidence.quantitative_fixed_rank` gives a characteristic set for the actual ordinary code, with cardinality at most `ordinaryCountConstant S f R * G.g + 1` and the explicit polynomial length cost. The same theorem links that code's finite membership semantics to the executable input-list update and its fixed-cap operation bound. This is a list/grammar operation bound, not benchmarked running time. The uncapped cost and the shared negative family were already verified in `evidence_boundary` and `diagonal_required_word`.
- (b) `P13.Observation.quantitative_representatives` gives one procedure with a fixed bounded regular codomain whenever class growth is polynomial. It returns the input at one hole and runs the verified scan for the joint typing from two holes on. On every outside word the output is distribution-equivalent, with the same length and both observed types, at debit at most `B * (length + 1)^2`, with `B` independent of the word. The existing negative results in `independent_observation_failure` and the restricted-class growth dichotomy are unchanged.
- The smoke check evaluates the one-hole branch and checks length preservation of the two-hole branch. Both exported theorems are in the axiom audit. No TeX or PDF edits.
