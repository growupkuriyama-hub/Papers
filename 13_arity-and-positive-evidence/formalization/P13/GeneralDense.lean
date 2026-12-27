import P13.GeneralHeight
import P13.GeneralExchange

/-! Replacements in the components of a tuple, with the numbers of pieces and of
inserted letters added up. -/
namespace P13.General

open Finset

variable {A N : Type*} {G : Grammar A N}

theorem Ed_spell {κ b : ℕ × ℕ → ℕ} {ys zs : ℕ → Tup A} : ∀ (l : List (Sym A)),
    (∀ p ∈ vars l, Ed (κ p) (b p) (comp (ys p.1) p.2) (comp (zs p.1) p.2)) →
    Ed ((vars l).map κ).sum ((vars l).map b).sum (spell ys l) (spell zs l)
  | [], _ => .same []
  | Sum.inl a :: l, h => (Ed_spell l h).pre [a]
  | Sum.inr p :: l, h => (h p (by simp [vars])).app (Ed_spell l fun q hq => h q (by simp [vars, hq]))

/-- Componentwise replacement, with the numbers of pieces and of inserted letters added up. -/
def EdT (K β : ℕ) (y z : Tup A) : Prop :=
  ∃ κ b : ℕ → ℕ, (∀ j, Ed (κ j) (b j) (comp y j) (comp z j)) ∧
    ∑ j ∈ range y.length, κ j ≤ K ∧ ∑ j ∈ range y.length, b j ≤ β

theorem EdT_rows {κ b : ℕ × ℕ → ℕ} {ys zs : ℕ → Tup A} (rows : List (List (Sym A))) :
    (∀ p ∈ vars rows.flatten, Ed (κ p) (b p) (comp (ys p.1) p.2) (comp (zs p.1) p.2)) →
    EdT ((vars rows.flatten).map κ).sum ((vars rows.flatten).map b).sum
      (rows.map (spell ys)) (rows.map (spell zs)) := by
  induction rows with
  | nil => intro _; exact ⟨fun _ => 0, fun _ => 0, fun j => .same _, by simp, by simp⟩
  | cons row rows ih =>
    intro h
    simp only [List.flatten_cons, vars_append, List.mem_append, List.map_append,
      List.sum_append] at h ⊢
    obtain ⟨k, c, h1, h2, h3⟩ := ih fun p hp => h p (Or.inr hp)
    refine ⟨fun j => Nat.casesOn j ((vars row).map κ).sum k,
      fun j => Nat.casesOn j ((vars row).map b).sum c, fun j => ?_, ?_, ?_⟩
    · cases j with
      | zero => exact Ed_spell row fun p hp => h p (Or.inl hp)
      | succ j => exact h1 j
    · rw [List.map_cons, List.length_cons, Finset.sum_range_succ', add_comm]
      exact Nat.add_le_add_left h2 _
    · rw [List.map_cons, List.length_cons, Finset.sum_range_succ', add_comm]
      exact Nat.add_le_add_left h3 _

theorem comp_of_ge {y : Tup A} {j : ℕ} (h : y.length ≤ j) : comp y j = [] := by
  simp [comp, List.getElem?_eq_none h]

theorem sum_comp_length (y : Tup A) : ∑ j ∈ range y.length, (comp y j).length = total y := by
  rw [← total_map, comp_range]

theorem sum_ones {α : Type*} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem sum_list_range (g : ℕ → ℕ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end P13.General
