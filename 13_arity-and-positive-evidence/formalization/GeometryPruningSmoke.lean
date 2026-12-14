import P13.GeometryExactTrimRepair

open P13.MCFG P13.MCFG.PrintedTrimGap P13.MCFG.Successful P13.MCFG.Geometry

private def counted : P13.Lower.CountedMCFG Unit Bool where
  grammar := grammar
  start := false
  rootFan := rfl
  ruleTable := {⟨false,rootRule⟩}
  exactRules := by
    rintro ⟨X,r⟩
    cases X
    · change _↔r ∈ ({rootRule} : Set _)
      simp
    · change _↔r ∈ (∅ : Set _)
      simp

private theorem hLang : counted.lang.Nonempty := ⟨(rootTree.eval ⟨0,by decide⟩).val,rootTree,rfl⟩

-- The unwanted label from the formal counterexample is deleted.
example : ¬LiveLabel counted true := by
  rw [live_label_iff_has_rule counted rule_trim]
  rintro ⟨r,h⟩
  exact h

-- The legal language and thickness can be kept without adding a rule.
example : (trim counted hLang).lang=counted.lang := trim_lang counted hLang
example : PrintedTrimGap.LabelTrim (trim counted hLang).grammar (trim counted hLang).start :=
  pruned_label_trim counted hLang

private theorem one_letter_thickness : PositiveThickness counted 1 := by
  refine ⟨le_rfl,?_⟩
  intro X r h
  cases X
  · change r∈({rootRule} : Set _) at h
    have hr := Set.mem_singleton_iff.mp h
    subst r
    refine ⟨rootTree,?_,?_⟩
    · exact .root (Set.mem_singleton _) _
    · decide
  · exact (Set.not_mem_empty _ h).elim

-- The same input that refutes printed label productivity has a repaired
-- witness with exact positive thickness one, not just an upper bound.
example : ∃ P : ShortPlan (trim counted hLang).grammar,
    (Finset.univ : Finset (Retained counted)).sup P.τ = 1 := by
  obtain ⟨_,_,_,_,_,P,T,_,hLeast,hBounds,_,_,_,_⟩ :=
    geometry_after_pruning counted hLang PrintedTrimGap.good rule_trim
  have hT : T≤1 := (hLeast 1).mp one_letter_thickness
  refine ⟨P,le_antisymm (hBounds.1.trans hT) ?_⟩
  exact Nat.succ_le_of_lt ((P.τ_positive (trim counted hLang).start).trans_le
    (Finset.le_sup (Finset.mem_univ _)))
