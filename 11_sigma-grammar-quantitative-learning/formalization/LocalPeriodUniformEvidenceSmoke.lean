import P11.LocalPeriodExecutableEvidenceDegree

open P11.FixedTyping
open P11.FixedTyping.LocalPeriod

-- Concrete cost includes the two types, a two-letter block and the
-- short final suffix. The bound charges the original normalization
-- budget, not an already normalized or type-refined grammar.
example : transientCost 2 1 1 1 1 1 ≤
    (2*(1+1)*max 2 (2*localPowerConstant 2 1 1 1*(1^17*1^5))+2)*1^27 :=
  transientCost_degree (D:=2) (states:=1) (r:=1) (M:=1)
    (N:=1) (T:=1) (Γ:=1) (n₀:=1) (t₀:=1) (by decide) (by decide) (by decide)

#check GeneralCFG.representative_degree_28_from_general
#check GeneralCFG.uniform_word_evidence_degree_30
#check GeneralCFG.evidence_degree_30_for_letter_types
