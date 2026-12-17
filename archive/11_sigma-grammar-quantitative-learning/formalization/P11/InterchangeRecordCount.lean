import P11.CFGInterchangeWeights
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Conditional counting for interchange records. The input is
a sequence of *indices*. Words for different indices may coincide.
The premise left to the grammar argument is that one record
fixes the inside index set and that it forms a consecutive block. -/

namespace P11.FixedTyping.Interchange

variable {A : Type*} [DecidableEq A]

def blockArrangements (inside outside : List A) : Finset (List A) :=
  (((inside.permutations.toFinset.product outside.permutations.toFinset).product
    (Finset.range (outside.length+1))).image
      (fun ((mid,ext),i) => ext.take i ++ mid ++ ext.drop i))

theorem mem_blockArrangements {inside outside pre mid post : List A}
    (hm : mid.Perm inside) (he : (pre++post).Perm outside) :
    pre++mid++post ∈ blockArrangements inside outside := by
  apply Finset.mem_image.mpr
  refine ⟨((mid,pre++post),pre.length),?_,?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact List.mem_toFinset.mpr (List.mem_permutations.mpr hm)
    · exact List.mem_toFinset.mpr (List.mem_permutations.mpr he)
    · apply Finset.mem_range.mpr
      have hl := he.length_eq
      simp only [List.length_append] at hl
      omega
  · change (pre++post).take pre.length++mid++(pre++post).drop pre.length=pre++mid++post
    rw [List.take_left,List.drop_left]

theorem blockArrangements_card (inside outside : List A) :
    (blockArrangements inside outside).card ≤ inside.length.factorial*(outside.length+1).factorial := by
  have hi : inside.permutations.toFinset.card ≤ inside.length.factorial := by
    simpa only [List.length_permutations] using List.toFinset_card_le inside.permutations
  have ho : outside.permutations.toFinset.card ≤ outside.length.factorial := by
    simpa only [List.length_permutations] using List.toFinset_card_le outside.permutations
  unfold blockArrangements
  apply Finset.card_image_le.trans
  have hcross := Finset.card_product
    (inside.permutations.toFinset.product outside.permutations.toFinset)
    (Finset.range (outside.length+1))
  change ((inside.permutations.toFinset.product outside.permutations.toFinset).product
    (Finset.range (outside.length+1))).card = _ at hcross
  have hp := Finset.card_product inside.permutations.toFinset outside.permutations.toFinset
  change (inside.permutations.toFinset.product outside.permutations.toFinset).card = _ at hp
  rw [hcross,hp,Finset.card_range,Nat.factorial_succ]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi ho)).trans_eq (by ac_rfl)

private theorem choose_mono_half (n : ℕ) {k j : ℕ} (hk : k ≤ j) (hj : j ≤ n/2) :
    n.choose k ≤ n.choose j := by
  induction j with
  | zero =>
    have he : k=0 := by omega
    rw [he]
  | succ j ih =>
    by_cases h : k ≤ j
    · exact (ih h (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    · have he : k=j+1 := by omega
      rw [he]

private theorem choose_le_balanced {n t j : ℕ} (hj : j ≤ n) (h₁ : t ≤ j) (h₂ : t ≤ n-j) :
    n.choose t ≤ n.choose j := by
  by_cases h : j ≤ n/2
  · exact choose_mono_half n h₁ h
  · rw [← Nat.choose_symm hj]
    exact choose_mono_half n h₂ (by omega)

theorem factorial_record_capacity {n t j : ℕ} (hj : j ≤ n) (h₁ : t ≤ j) (h₂ : t ≤ n-j) :
    n.choose t*(j.factorial*(n-j+1).factorial) ≤ (n+1)*n.factorial := by
  have hc := choose_le_balanced hj h₁ h₂
  have hprod := Nat.choose_mul_factorial_mul_factorial hj
  rw [Nat.factorial_succ (n-j)]
  calc
    _ ≤ n.choose j*(j.factorial*((n-j+1)*(n-j).factorial)) := Nat.mul_le_mul_right _ hc
    _ = (n-j+1)*(n.choose j*j.factorial*(n-j).factorial) := by ac_rfl
    _ ≤ _ := by rw [hprod]; exact Nat.mul_le_mul_right _ (by omega)

/-- From the balanced inside-set bounds for each record, obtain the
binomial lower bound on the number of different records, in integer
form. The factor M+1 allows all positions of the consecutive block. -/
theorem record_count {R : Type*} [DecidableEq R] (xs : List A) (hn : xs.Nodup)
    (stamp : List A → R) (t : ℕ)
    (h : ∀ r ∈ xs.permutations.toFinset.image stamp,
      ∃ inside outside : List A, inside.length+outside.length=xs.length ∧
        t ≤ inside.length ∧ t ≤ outside.length ∧
        ∀ ys ∈ xs.permutations.toFinset, stamp ys=r →
          ∃ pre mid post, ys=pre++mid++post ∧ mid.Perm inside ∧ (pre++post).Perm outside) :
    xs.length.choose t ≤ (xs.permutations.toFinset.image stamp).card*(xs.length+1) := by
  let S := xs.permutations.toFinset
  let R₀ := S.image stamp
  let n := xs.length
  have htot : S.card=n.factorial := by
    rw [show S=xs.permutations.toFinset from rfl, List.toFinset_card_of_nodup (xs.nodup_permutations hn),
      List.length_permutations]
  have hsum : S.card= ∑ r ∈ R₀, (S.filter fun y => stamp y=r).card := by
    apply Finset.card_eq_sum_card_fiberwise (f:=stamp)
    intro x hx
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hcap (r) (hr : r ∈ R₀) :
      n.choose t*(S.filter fun y => stamp y=r).card ≤ (n+1)*n.factorial := by
    obtain ⟨inside,outside,hl,hi,ho,ha⟩ := h r hr
    have hsub : S.filter (fun y => stamp y=r) ⊆ blockArrangements inside outside := by
      intro y hy
      obtain ⟨hyS,hyR⟩ := Finset.mem_filter.mp hy
      obtain ⟨pre,mid,post,rfl,hpm,hpe⟩ := ha y hyS hyR
      exact mem_blockArrangements hpm hpe
    have hcap₁ := (Finset.card_le_card hsub).trans (blockArrangements_card inside outside)
    have hlen : outside.length=n-inside.length := by dsimp only [n]; omega
    rw [hlen] at ho hcap₁
    exact (Nat.mul_le_mul_left _ hcap₁).trans
      (factorial_record_capacity (show inside.length ≤ n by dsimp only [n]; omega) hi ho)
  have hh : n.choose t * n.factorial ≤ R₀.card*((n+1)*n.factorial) := by
    conv_lhs => rw [← htot,hsum,Finset.mul_sum]
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Finset.sum_le_sum hcap
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  simpa only [Nat.mul_assoc] using hh

theorem balanced_choose_exponential (t : ℕ) : 2^t ≤ (2*t).choose t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : (2*t+1).choose (t+1) = (2*t+1).choose t := by
      have hsym := Nat.choose_symm (show t ≤ 2*t+1 by omega)
      rw [show 2*t+1-t=t+1 by omega] at hsym
      exact hsym
    rw [show 2*(t+1)=(2*t+1)+1 by omega,Nat.choose_succ_succ,h,pow_succ]
    have hu := ih.trans (Nat.choose_le_choose t (show 2*t ≤ 2*t+1 by omega))
    omega

/-- The record lower bound has an explicit exponential numerator.
The grammar still has to supply the actual record decomposition
hypothesis of `record_count`. -/
theorem quarter_choose_exponential (n : ℕ) : 2^(n/4) ≤ n.choose (n/4) := by
  have h := Nat.div_mul_le_self n 4
  exact (balanced_choose_exponential (n/4)).trans
    (Nat.choose_le_choose (n/4) (by omega))

end P11.FixedTyping.Interchange
