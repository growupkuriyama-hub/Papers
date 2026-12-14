import P13.Stage5RuleDistances

open P13.MCFG P13.MCFG.Stage5 P13.MCFG.PrintedTrimGap P13.MCFG.Successful P13.MCFG.Geometry

private def C : P13.Lower.CountedMCFG Unit Bool where
  grammar := grammar
  start := false
  rootFan := rfl
  ruleTable := {⟨false,rootRule⟩}
  exactRules := by
    rintro ⟨X,r⟩
    cases X
    · change _↔r∈({rootRule} : Set _)
      simp
    · change _↔r∈(∅ : Set _)
      simp

private theorem hL : C.lang.Nonempty := ⟨(rootTree.eval ⟨0,by decide⟩).val,rootTree,rfl⟩
private noncomputable def P : ShortPlan (trim C hL).grammar :=
  Classical.choice (label_trim_short_plan (pruned_label_trim C hL))

example (t : Tree (trim C hL).grammar (trim C hL).start) :
    t.weight=P.τ (trim C hL).start + Tree.excess P t :=
  tree_weight_telescope P t

example (p : DependencyPath (trim C hL).grammar (trim C hL).start (trim C hL).start) :
    ∃ q : DependencyPath (trim C hL).grammar (trim C hL).start (trim C hL).start,
      q.edgeCount<Fintype.card (Retained C) ∧ q.cost P≤p.cost P :=
  DependencyPath.short_simplify P p
