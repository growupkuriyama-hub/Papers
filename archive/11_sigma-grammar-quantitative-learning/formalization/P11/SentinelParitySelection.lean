import P11.SentinelScaleSchedule
import P11.SentinelCodeWeights

/-! A parity selection loses at most half of the good eligible
levels. Factor-four scale separation gives a superincreasing
family of virtual code values, even if literal words repeat. -/

namespace P11.FixedTyping.Grid

/-- An integer form of the scale-count lower bound, on any
interval all of whose levels are eligible for the value cap. -/
theorem select_interval_parity (B h : ℕ) (s : Finset ℕ) {l u J : ℕ} (hu : u ≤ J) :
    ∃ t ⊆ (Finset.Ico l u).filter (Good B h s),
      u-l ≤ 2*t.card+badCount B h s J ∧
      ∃ bit, ∀ i ∈ t, i%2=bit := by
  classical
  let I := Finset.Ico l u
  let good := I.filter (Good B h s)
  let badI := I.filter (fun i => ¬Good B h s i)
  let even := good.filter (fun i => i%2=0)
  let odd := good.filter (fun i => i%2≠0)
  have hc : good.card+badI.card=u-l :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).trans (Nat.card_Ico l u)
  have hp : even.card+odd.card=good.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have hl : badI.card ≤ badCount B h s J := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_Ico.mp hi₁).2.trans_le hu),hi₂⟩
  by_cases hle : odd.card ≤ even.card
  · exact ⟨even,Finset.filter_subset _ _,by omega,0,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
  · refine ⟨odd,Finset.filter_subset _ _,by omega,1,?_⟩
    intro i hi
    have ht := (Finset.mem_filter.mp hi).2
    have hh := Nat.mod_lt i (by decide : 0<2)
    omega

/-- Two same-parity indices in the eligible range have virtual
weights separated by a factor of at least four. -/
theorem scale_ratio_four {B d₀ i j x y : ℕ} (hB : 8 ≤ B)
    (hij : j+2 ≤ i) (hel : d₀ ≤ B^j) (hx : B^i+d₀ ≤ x) (hy : y<B^(j+1)+d₀) :
    4*y ≤ x := by
  have hB' : 0<B := by omega
  have hk := Nat.pow_le_pow_right hB' (show j ≤ j+1 by omega)
  have hden : y ≤ 2*B^(j+1) := by omega
  calc
    4*y ≤ 4*(2*B^(j+1)) := Nat.mul_le_mul_left _ hden
    _ = 8*B^(j+1) := by rw [← Nat.mul_assoc]
    _ ≤ B*B^(j+1) := Nat.mul_le_mul_right _ hB
    _ = B^(j+2) := (pow_succ' B (j+1)).symm
    _ ≤ B^i := Nat.pow_le_pow_right hB' hij
    _ ≤ x := (Nat.le_add_right ..).trans hx

theorem parity_values_superincreasing {B d₀ Λ bit : ℕ} (hB : 8 ≤ B) (hΛ : 0<Λ)
    (xs : List ℕ) (val : ℕ → ℕ)
    (hdesc : xs.Pairwise (· > ·))
    (h : ∀ i ∈ xs, i%2=bit ∧ d₀ ≤ B^i ∧ B^i+d₀ ≤ val i ∧
      val i<B^(i+1)+d₀ ∧ B^(i+1)+d₀ ≤ Λ/4) :
    CodeWeights.Superincreasing (xs.map val) ∧ (xs.map val).sum<Λ := by
  have hB' : 0<B := by omega
  have hpos : ∀ x ∈ xs.map val, 0<x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (Nat.pow_pos hB').trans_le ((Nat.le_add_right ..).trans (h i hi).2.2.1)
  have hr : CodeWeights.ratioChain (xs.map val) := by
    induction xs with
    | nil => trivial
    | cons i xs ih =>
      cases xs with
      | nil => trivial
      | cons j xs =>
        obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hdesc
        have he := h i (by simp)
        have hf := h j (by simp)
        have hij := hi j (by simp)
        have hm : j+2 ≤ i := by have h₁ := he.1; have h₂ := hf.1; omega
        have h4 := scale_ratio_four hB hm hf.2.1 he.2.2.1 hf.2.2.2.1
        exact ⟨by omega,ih ht (fun k hk => h k (List.mem_cons_of_mem _ hk))
          (fun k hk => hpos k (List.mem_cons_of_mem _ hk))⟩
  have hs := CodeWeights.superincreasing_of_ratio _ hpos hr
  refine ⟨hs,?_⟩
  cases xs with
  | nil => simpa using hΛ
  | cons i xs =>
    have hi := h i (by simp)
    have htop : val i<Λ/4 := hi.2.2.2.1.trans_le hi.2.2.2.2
    have htail : (xs.map val).sum<val i := hs.1
    simp only [List.map_cons,List.sum_cons]
    omega

end P11.FixedTyping.Grid
