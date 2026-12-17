import P11.ExecutableWordLearner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit finite-inventory bounds for the executable learner.
These bounds certify candidate counts and saturation fuel, not a
cost model for all of the underlying data-structure operations. -/

namespace P11.FixedTyping.DirectWordRec

open FreeMonoid NullableBinaryCFG
variable {A M : Type*} [DecidableEq A] [Monoid M] [DecidableEq M]

def evidenceLength (D : Finset (List A)) : ℕ := ∑ w ∈ D, (w.length+1)

theorem cuts_card (w : List A) : (cuts w).card ≤ w.length+1 := by
  exact Finset.card_image_le.trans (by simp)

theorem slices_card (w : List A) : (slices w).card ≤ (w.length+1)^2 := by
  calc
    _ ≤ ∑ p ∈ cuts w, ((cuts p.2).image fun b => (p.1,b.1,b.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cuts w, (w.length+1) := by
      apply Finset.sum_le_sum
      rintro ⟨x,y⟩ h
      have hl := congrArg List.length (cuts_spec.mp h)
      rw [List.length_append] at hl
      exact Finset.card_image_le.trans ((cuts_card y).trans (by omega))
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul,pow_two]
      exact Nat.mul_le_mul_right _ (cuts_card w)

private theorem sum_sq_le_sq_sum {ι : Type*} (f : ι → ℕ) (s : Finset ι) :
    (∑ a ∈ s, f a ^ 2) ≤ (∑ a ∈ s, f a)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    nlinarith only [ih, Nat.zero_le (f a * (∑ x ∈ s, f x))]

theorem observations_card (D : Finset (List A)) : (observations D).card ≤ (evidenceLength D)^2 := by
  exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun w _ => slices_card w))).trans
    (sum_sq_le_sq_sum (fun w => w.length+1) D)

theorem factors_card (D : Finset (List A)) : (factors D).card ≤ (evidenceLength D)^2 :=
  Finset.card_image_le.trans (observations_card D)

variable [Fintype A]

/-- Number of tested tuples for the raw unit and binary productions,
before any filtering or deduplication. -/
theorem wordTable_rule_card (s : FreeMonoid A →* M) (D : Finset (List A)) :
    let n := (factors D).card
    let R := wordTable s D
    R.empty.card ≤ n ∧ R.letter.card ≤ Fintype.card A*n ∧
      R.unit.card ≤ n^2 ∧ R.pair.card ≤ n^3 := by
  dsimp only
  have h : Fintype.card (WordName D) = (factors D).card := Fintype.card_coe _
  refine ⟨?_,?_,?_,?_⟩
  · simpa [h] using (Finset.card_filter_le (Finset.univ : Finset (WordName D)) (fun p => p.val=[]))
  · simpa [h,Fintype.card_prod,Nat.mul_comm] using
      (Finset.card_filter_le Finset.univ (fun p : WordName D × A => p.1.val=[p.2]))
  · simpa [h,Fintype.card_prod,pow_two] using
      (Finset.card_filter_le Finset.univ (fun p : WordName D × WordName D =>
        related s D p.1.val p.2.val = true))
  · simpa [h,Fintype.card_prod,pow_succ,Nat.mul_assoc] using
      (Finset.card_filter_le Finset.univ (fun p : WordName D × WordName D × WordName D =>
        p.1.val=p.2.1.val++p.2.2.val))

private theorem inventoryArithmetic (a n f d e l u p : ℕ)
    (hn : 1 ≤ n) (hd : d ≤ n) (hf : f ≤ n^2)
    (he : e ≤ f) (hl : l ≤ a*f) (hu : u ≤ f^2) (hp : p ≤ f^3) :
    e*d+l*d^2+(u*d^2+p*d^3) ≤ (a+3)*n^9 := by
  have hb₁ : n^2*n ≤ n^9 := by
    rw [show n^2*n=n^3 by ring]
    exact Nat.pow_le_pow_right hn (by decide)
  have hb₂ : n^2*n^2 ≤ n^9 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hn (by decide)
  have hb₃ : (n^2)^2*n^2 ≤ n^9 := by
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hn (by decide)
  have hb₄ : (n^2)^3*n^3 = n^9 := by ring
  have h₁ := (Nat.mul_le_mul (he.trans hf) hd).trans hb₁
  have h₂ : l*d^2 ≤ a*n^9 := (Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left a hf))
    (Nat.pow_le_pow_left hd 2)).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left a hb₂)
  have h₃ := (Nat.mul_le_mul (hu.trans (Nat.pow_le_pow_left hf 2))
    (Nat.pow_le_pow_left hd 2)).trans hb₃
  have h₄ := (Nat.mul_le_mul (hp.trans (Nat.pow_le_pow_left hf 3))
    (Nat.pow_le_pow_left hd 3)).trans_eq hb₄
  have hsum := Nat.add_le_add (Nat.add_le_add h₁ h₂) (Nat.add_le_add h₃ h₄)
  exact hsum.trans_eq (by ring)

set_option maxHeartbeats 1000000 in
/-- For the combined positive-data and query budget, both the actual
chart fuel and the complete clause inventory are polynomial. The
bounds count positions including empty spans. -/
theorem wordMembership_inventory (s : FreeMonoid A →* M) (D : Finset (List A)) (w : List A) :
    let n := evidenceLength D + w.length+2
    Fintype.card (RuleTable.SpanCell (WordName D) w) ≤ n^4 ∧
      ((wordTable s D).spanClauses w).card ≤ (Fintype.card A+3)*n^9 := by
  dsimp only
  let n := evidenceLength D + w.length+2
  let R := wordTable s D
  let d := w.length+1
  let a := Fintype.card A
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hd : d ≤ n := by dsimp [d,n]; omega
  have hf : (factors D).card ≤ n^2 :=
    (factors_card D).trans (Nat.pow_le_pow_left (by dsimp [n]; omega) _)
  have hcard : Fintype.card (WordName D) = (factors D).card := Fintype.card_coe _
  constructor
  · rw [RuleTable.spanCells_card, hcard, show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hd _)
  · obtain ⟨he,hl,hu,hp⟩ := wordTable_rule_card s D
    exact (R.spanClauses_card w).trans
      (inventoryArithmetic a n (factors D).card d R.empty.card R.letter.card
        R.unit.card R.pair.card hn hd hf he hl hu hp)

end P11.FixedTyping.DirectWordRec
