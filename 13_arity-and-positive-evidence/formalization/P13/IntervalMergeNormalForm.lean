import P13.IntervalMergeLive

/-! Lemma 2.2: the full normalization on the counted, successfully
reduced grammar interface. The language, rank bound, counted size,
ordinary shortest-yield parameter, and rule thickness are connected
to the same trimmed native grammar. The separate epsilon bit is not
involved in the positive-rule normalization. -/
namespace P13.IntervalMerge.Whole

open P11.FixedTyping P13.MCFG P13.Lower P13.IntervalMerge
open scoped BigOperators
variable {A N : Type*} (C : CountedMCFG A N) (O : OrderedOnly C.grammar)

theorem normalized_nonempty (h : C.lang.Nonempty) : (normalized C O).lang.Nonempty :=
  (normalized_language C O).symm ▸ h

noncomputable def reduced (h : C.lang.Nonempty) :
    CountedMCFG A (Successful.Retained (normalized C O)) :=
  Successful.trim (normalized C O) (normalized_nonempty C O h)

theorem nonadjacency_normal_form [Fintype N] (P : ShortPlan C.grammar)
    (hLive : ∀ X,Successful.LiveLabel C X) (hL : C.lang.Nonempty)
    {f r : ℕ} (hf : ∀ X,C.grammar.fan X≤f) (hR : C.RuleRankLE r) :
    let B := reduced C O hL
    let P' := retainedShortPlan C O P
    B.lang=C.lang ∧ B.grammar.Good ∧
      (∀ X,B.grammar.fan X≤f) ∧ B.RuleRankLE r ∧
      B.g≤2^(f-1)*C.g ∧ maxTau B P'=maxTau C P ∧
      ThicknessLE B.grammar B.start (2^(f-1)*C.g*(1+maxTau C P)) := by
  classical
  let B := reduced C O hL
  let P' := retainedShortPlan C O P
  have hSz : B.g≤2^(f-1)*C.g :=
    (Successful.trim_size (normalized C O) (normalized_nonempty C O hL)).trans (normalized_size C O hf)
  have hTau : maxTau B P'=maxTau C P := maxTau_preserved C O P hLive
  have hLanguage : B.lang=C.lang :=
    (Successful.trim_lang (normalized C O) (normalized_nonempty C O hL)).trans (normalized_language C O)
  have hEach (X : Successful.Retained (normalized C O)) : P'.τ X≤maxTau C P := by
    rw [← hTau]
    exact Finset.le_sup (f:=P'.τ) (Finset.mem_univ _)
  change B.lang=C.lang ∧ B.grammar.Good ∧
      (∀ X,B.grammar.fan X≤f) ∧ B.RuleRankLE r ∧
      B.g≤2^(f-1)*C.g ∧ maxTau B P'=maxTau C P ∧
      ThicknessLE B.grammar B.start (2^(f-1)*C.g*(1+maxTau C P))
  refine ⟨hLanguage,Successful.good _ (normalized_good C O),
    fun X => normalized_fan C O hf X.val,
    Successful.trim_rank _ (normalized_nonempty C O hL) (normalized_rank C O hR),
    hSz,hTau,?_⟩
  obtain ⟨T,_,hW⟩ := Successful.trim_thick_exists (normalized C O) (normalized_nonempty C O hL)
  have hUses : ∀ X (r : Shape A _ B.grammar.fan X),r ∈ B.grammar.rules X → ∃ t : Tree B.grammar B.start,Uses r t := by
    intro X r hr
    obtain ⟨t,ht,_⟩ := hW X r hr
    exact ⟨t,ht⟩
  have hB := counted_thickness_from_short B P' (maxTau C P) hEach hUses
  intro X r hr
  obtain ⟨t,ht,hT⟩ := hB X r hr
  exact ⟨t,ht,hT.trans (Nat.mul_le_mul_right _ hSz)⟩

end P13.IntervalMerge.Whole
