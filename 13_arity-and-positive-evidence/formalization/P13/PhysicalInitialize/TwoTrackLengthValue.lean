import P13.PhysicalInputRead.TwoTrackCounterValue

/-! Variable-width, little-endian binary length register. The empty
list encodes zero. A new high bit is created only on overflow. -/
namespace P11.Complexity.WorkTape.TwoTrack.Length

open Counter (value)

def bump : List Bool → List Bool
  | [] => [true]
  | false::w => true::w
  | true::w => false::bump w

theorem bump_value (w : List Bool) : value (bump w)=value w+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [bump,value,ih] <;> omega

theorem bump_width (w : List Bool) : w.length≤(bump w).length ∧ (bump w).length≤w.length+1 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [bump,ih.1,ih.2]

theorem bump_grows (w : List Bool) :
    (bump w).length=w.length+1 ↔ value w+1=2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false =>
      have ht := Counter.value_lt w
      simp only [bump,List.length_cons,value,Bool.false_eq_true,if_false,
        Nat.zero_add,pow_succ]
      omega
    | true =>
      simp only [bump,List.length_cons,Nat.add_left_inj,pow_succ,value,if_true]
      rw [ih]
      omega

def Canonical (w : List Bool) : Prop := w=[] ∨ 2^(w.length-1)≤value w

theorem bump_canonical {w : List Bool} (h : Canonical w) : Canonical (bump w) := by
  right
  have hv := bump_value w
  have hb := bump_width w
  by_cases hw : (bump w).length=w.length+1
  · have hg := (bump_grows w).mp hw
    rw [hw,Nat.add_sub_cancel,hv,hg]
  · have he : (bump w).length=w.length := by omega
    rw [he,hv]
    rcases h with h | h
    · subst w; decide
    · exact h.trans (Nat.le_succ _)

theorem canonical_width_le {w : List Bool} {W : ℕ} (h : Canonical w)
    (hv : value w<2^W) : w.length≤W := by
  rcases h with rfl | h
  · simp
  by_contra hn
  have h₁ : W≤w.length-1 := by omega
  have h₂ : 2^W≤(2 : ℕ)^(w.length-1) := Nat.pow_le_pow_right (by decide) h₁
  omega

/-- The representation has the least width sufficient for its value,
including a width-zero representation of zero. -/
theorem canonical_width_iff {w : List Bool} {W : ℕ} (h : Canonical w) :
    w.length≤W ↔ value w<2^W := by
  exact ⟨fun hw => (Counter.value_lt w).trans_le (Nat.pow_le_pow_right (by decide) hw),
    canonical_width_le h⟩

def width (n : ℕ) : ℕ := if n=0 then 0 else n.log2+1

theorem fits_width (n : ℕ) : n<2^width n := by
  by_cases h : n=0
  · simp [h,width]
  · simpa only [width,if_neg h] using (Nat.log2_lt h).mp (Nat.lt_succ_self n.log2)

theorem width_min {n W : ℕ} (h : n<2^W) : width n≤W := by
  by_cases h₀ : n=0
  · simp [width,h₀]
  · simpa only [width,if_neg h₀] using (Nat.log2_lt h₀).mpr h

theorem canonical_exact_width {w : List Bool} (h : Canonical w) :
    w.length=width (value w) :=
  Nat.le_antisymm (canonical_width_le h (fits_width (value w))) (width_min (Counter.value_lt w))

end P11.Complexity.WorkTape.TwoTrack.Length
