import P13.GeometryPruning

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
