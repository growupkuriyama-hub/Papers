import P13.IntervalMergeRuleThickness

/-! The rule-only trim condition introduced in the printed definition
does not imply that each declared nonterminal has a positive yield.
The witness is a good constant-rule grammar with one unused name. -/
namespace P13.MCFG.PrintedTrimGap
open P13.Lower

def RuleTrim {A N : Type*} (G : Grammar A N) (start : N) : Prop :=
  ∀ X (r : Shape A N G.fan X), r∈G.rules X → ∃ t : Tree G start, Uses r t

def rootRule : Shape Unit Bool (fun _ => 1) false where
  rank := 0
  child := Fin.elim0
  template := ⟨fun _ => [.inl ()],by intro i; simp,by
    simp [List.ofFn_succ,enumerate,readVars]⟩

def grammar : Grammar Unit Bool where
  fan := fun _ => 1
  fan_pos := fun _ => by decide
  rules
    | false => {rootRule}
    | true => ∅

private theorem rootLegal : rootRule∈grammar.rules false := Set.mem_singleton _
private def rootKids (i : Fin rootRule.rank) : Tree grammar (rootRule.child i) := Fin.elim0 i
def rootTree : Tree grammar false := .node rootRule rootLegal rootKids

theorem good : grammar.Good := by
  intro X r h
  cases X
  · change r∈({rootRule} : Set _) at h
    have hr := Set.mem_singleton_iff.mp h
    subst r
    refine ⟨fun p => Fin.elim0 p,fun i p q v w h => Fin.elim0 v.1⟩
  · change r∈(∅ : Set _) at h
    exact (Set.not_mem_empty _ h).elim

theorem rule_trim : RuleTrim grammar false := by
  intro X r h
  cases X
  · change r∈({rootRule} : Set _) at h
    have hr := Set.mem_singleton_iff.mp h
    subst r
    exact ⟨rootTree,.root rootLegal rootKids⟩
  · change r∈(∅ : Set _) at h
    exact (Set.not_mem_empty _ h).elim

theorem unused_has_no_yield : IsEmpty (Tree grammar true) := by
  refine ⟨fun t => ?_⟩
  cases t with
  | node r h _ =>
    change r∈(∅ : Set _) at h
    exact Set.not_mem_empty _ h

theorem no_short_plan : ¬Nonempty (ShortPlan grammar) :=
  fun ⟨P⟩ => unused_has_no_yield.false (P.tree true)

theorem rule_trim_does_not_imply_productive :
    grammar.Good ∧ RuleTrim grammar false ∧ Nonempty (Tree grammar false) ∧ ¬Nonempty (Tree grammar true) :=
  ⟨good,rule_trim,⟨rootTree⟩,fun ⟨t⟩ => unused_has_no_yield.false t⟩


/-- This is the nonterminal part of the stronger, earlier trim
hypothesis: every declared name occurs as a node of a successful tree. -/
def LabelTrim {A N : Type*} (G : Grammar A N) (start : N) : Prop :=
  ∀ X, ∃ (r : Shape A N G.fan X) (t : Tree G start), Uses r t

private theorem used_label_has_tree {A N : Type*} {G : Grammar A N} {X Y : N}
    {r : Shape A N G.fan X} {t : Tree G Y} (h : Uses r t) : Nonempty (Tree G X) := by
  induction h with
  | root hr kids => exact ⟨.node r hr kids⟩
  | down _ _ ih => exact ih

theorem label_trim_productive {A N : Type*} {G : Grammar A N} {start : N}
    (h : LabelTrim G start) : ∀ X, Nonempty (Tree G X) := by
  intro X
  obtain ⟨r,t,ht⟩ := h X
  exact used_label_has_tree ht

theorem label_trim_short_plan {A N : Type*} {G : Grammar A N} {start : N}
    (h : LabelTrim G start) : Nonempty (ShortPlan G) :=
  ShortPlan.exists_of_productive (label_trim_productive h)

theorem label_and_rule_trim_bound {A N : Type*} [Fintype N] (C : CountedMCFG A N)
    (hR : RuleTrim C.grammar C.start) (hV : LabelTrim C.grammar C.start) :
    ∃ P : ShortPlan C.grammar,
      ThicknessLE C.grammar C.start (C.g*(1+(Finset.univ : Finset N).sup P.τ)) := by
  obtain ⟨P⟩ := label_trim_short_plan hV
  exact ⟨P,P13.IntervalMerge.counted_thickness_from_short C P _
    (fun _ => Finset.le_sup (Finset.mem_univ _)) hR⟩


private theorem rule_is_legal {A N : Type*} {G : Grammar A N} {X Y : N}
    {r : Shape A N G.fan X} {t : Tree G Y} (h : Uses r t) : r∈G.rules X := by
  induction h with
  | root hr kids => exact hr
  | down _ _ ih => exact ih

private theorem used_label_weight_le {A N : Type*} {G : Grammar A N} {X Y : N}
    {r : Shape A N G.fan X} {t : Tree G Y} (h : Uses r t) :
    ∃ u : Tree G X, u.weight≤t.weight := by
  induction h with
  | root hr kids => exact ⟨.node r hr kids,le_rfl⟩
  | @down Y q h kids j hSub ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u,hu.trans (Tree.child_weight_le q h kids j)⟩

theorem label_trim_parameter_le_thickness {A N : Type*} [Fintype N] {G : Grammar A N}
    {start : N} (hV : LabelTrim G start) (P : ShortPlan G) {T : ℕ} (hT : ThicknessLE G start T) :
    (Finset.univ : Finset N).sup P.τ≤T := by
  apply Finset.sup_le
  intro X _
  obtain ⟨r,t,ht⟩ := hV X
  obtain ⟨v,hv,hLen⟩ := hT X r (rule_is_legal ht)
  obtain ⟨u,hu⟩ := used_label_weight_le hv
  exact (P.least X u).trans (hu.trans hLen)

end P13.MCFG.PrintedTrimGap
