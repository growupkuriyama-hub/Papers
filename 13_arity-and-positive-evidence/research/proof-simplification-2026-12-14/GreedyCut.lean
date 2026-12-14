import Mathlib

/-!
Research draft only. Not imported by the existing Paper 13 Lake package.
The model uses the original parse tree's occurrences as V. Plan selects a
prefix of sibling subtrees and recurses into at most one further child.
No claim of a successful Lean build or of integration with the native MCFG API.
-/
namespace P13.Research.GreedyCut

def total {V : Type*} (f : V → ℕ) (xs : List V) : ℕ :=
  (xs.map f).sum

@[simp] theorem total_nil {V : Type*} (f : V → ℕ) :
    total f [] = 0 := rfl

@[simp] theorem total_cons {V : Type*} (f : V → ℕ) (a : V) (xs : List V) :
    total f (a :: xs) = f a + total f xs := rfl

theorem total_append {V : Type*} (f : V → ℕ) (xs ys : List V) :
    total f (xs ++ ys) = total f xs + total f ys := by
  simp [total, List.map_append, List.sum_append]

theorem split_budget {V : Type*} (f : V → ℕ) (xs : List V) (k : ℕ)
    (hk : k < total f xs) :
    ∃ pre a post, xs = pre ++ a :: post ∧
      total f pre ≤ k ∧ k < total f pre + f a := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    by_cases ha : k < f a
    · exact ⟨[], a, xs, rfl, by simp, by simpa using ha⟩
    · have hh : k - f a < total f xs := by
        simp only [total_cons] at hk
        omega
      obtain ⟨pre, b, post, he, hlo, hhi⟩ := ih (k - f a) hh
      refine ⟨a :: pre, b, post, ?_, ?_, ?_⟩
      · simp [he]
      · simp only [total_cons]
        omega
      · simp only [total_cons]
        omega

inductive Plan {V : Type*} (children : V → List V) : V → List V → Prop
  | whole (v : V) : Plan children v [v]
  | allChildren (v : V) : Plan children v (children v)
  | descend (v c : V) (pre post rs : List V)
      (h : children v = pre ++ c :: post)
      (p : Plan children c rs) : Plan children v (pre ++ rs)

/-- Direct target-budget selection. Abstract arithmetic/tree interface only. -/
theorem greedy_cut {V : Type*} (children : V → List V)
    (height excess mass : V → ℕ) (T : ℕ)
    (hT : 0 < T)
    (height_pos : ∀ v, 1 ≤ height v)
    (child_height : ∀ v c, c ∈ children v → height c < height v)
    (mass_bound : ∀ v, mass v ≤ T)
    (child_mass : ∀ v, total mass (children v) ≤ T)
    (excess_lo : ∀ v, total excess (children v) ≤ excess v)
    (excess_hi : ∀ v, excess v ≤ total excess (children v) + T)
    (v : V) (k : ℕ) (hk : k ≤ excess v) :
    ∃ rs, Plan children v rs ∧ total excess rs ≤ k ∧
      k < total excess rs + T ∧ total mass rs ≤ height v * T := by
  have aux : ∀ h : ℕ, ∀ v : V, height v = h → ∀ k : ℕ,
      k ≤ excess v →
      ∃ rs, Plan children v rs ∧ total excess rs ≤ k ∧
        k < total excess rs + T ∧ total mass rs ≤ height v * T := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro v hv k hk
      have hmT : T ≤ height v * T := by
        simpa using Nat.mul_le_mul_right T (height_pos v)
      by_cases hwhole : excess v ≤ k
      · refine ⟨[v], Plan.whole v, ?_, ?_, ?_⟩
        · simpa using hk
        · simp only [total_cons, total_nil, Nat.add_zero]
          omega
        · simp only [total_cons, total_nil, Nat.add_zero]
          exact le_trans (mass_bound v) hmT
      · by_cases hchildren : total excess (children v) ≤ k
        · refine ⟨children v, Plan.allChildren v, hchildren, ?_, ?_⟩
          · have := excess_hi v
            omega
          · exact le_trans (child_mass v) hmT
        · have hlt : k < total excess (children v) := by omega
          obtain ⟨pre, c, post, hs, hlo, hhi⟩ :=
            split_budget excess (children v) k hlt
          have hc : c ∈ children v := by simp [hs]
          have hcH : height c < height v := child_height v c hc
          have hcH' : height c < h := by omega
          have hk' : k - total excess pre ≤ excess c := by omega
          obtain ⟨rs, hp, hsl, hsu, hsm⟩ :=
            ih (height c) hcH' c rfl (k - total excess pre) hk'
          have hpre : total mass pre ≤ T := by
            have hh := child_mass v
            rw [hs, total_append, total_cons] at hh
            omega
          have hm : (height c + 1) * T ≤ height v * T :=
            Nat.mul_le_mul_right T (by omega)
          rw [Nat.add_mul, one_mul] at hm
          refine ⟨pre ++ rs, Plan.descend v c pre post rs hs hp, ?_, ?_, ?_⟩
          · rw [total_append]
            omega
          · rw [total_append]
            omega
          · rw [total_append]
            omega
  exact aux (height v) v rfl k hk

end P13.Research.GreedyCut
