import P13.GeneralRuleReach

/-! A lower potential on unexpanded nonterminals survives every
derivation. A designated rule with additional cost charges that
cost even when used under an arbitrary surrounding context. -/
namespace P13.OriginalThickness

open P11.FixedTyping
variable {A N : Type*} {G : GeneralCFG N A}

def costPotential (c : N→ℕ) (xs : List (A⊕N)) : ℕ :=
  (xs.map (Sum.elim (fun _ => 1) c)).sum

def viable (G : GeneralCFG N A) (c : N→ℕ) : Prop :=
  ∀ {X rhs},(X,rhs)∈G.rules → c X≤costPotential c rhs

theorem parse_weight_lower {c : N→ℕ} (hC : viable G c)
    {ss : List (A⊕N)} {u : List A} (h : G.Parse ss u) :
    costPotential c ss≤u.length := by
  induction h with
  | nil => exact le_rfl
  | letter h ih =>
    change 1+costPotential c _≤_
    simpa only [List.length_cons,Nat.add_comm] using Nat.add_le_add_left ih 1
  | step hr _ _ ih₁ ih₂ =>
    change c _+costPotential c _ ≤ _
    rw [List.length_append]
    exact Nat.add_le_add ((hC hr).trans ih₁) ih₂

theorem mark_weight_lower {c : N→ℕ} (hC : viable G c)
    (r : G.RuleName) {δ : ℕ} (hR : c r.val.1+δ≤costPotential c r.val.2)
    {ss : List (A⊕N)} {w : List A} (h : Uses G r ss w) :
    costPotential c ss+δ≤w.length := by
  induction h with
  | here p q =>
    have hp := parse_weight_lower hC p
    have hq := parse_weight_lower hC q
    simp only [costPotential,List.map_cons,List.sum_cons,Sum.elim_inr,List.length_append] at *
    omega
  | letter _ ih =>
    simp only [costPotential,List.map_cons,List.sum_cons,Sum.elim_inl,List.length_cons] at *
    omega
  | body hr p q ih =>
    have hB := hC hr
    have hq := parse_weight_lower hC q
    simp only [costPotential,List.map_cons,List.sum_cons,Sum.elim_inr,List.length_append] at *
    omega
  | later hr p q ih =>
    have hB := hC hr
    have hp := parse_weight_lower hC p
    simp only [costPotential,List.map_cons,List.sum_cons,Sum.elim_inr,List.length_append] at *
    omega

end P13.OriginalThickness
