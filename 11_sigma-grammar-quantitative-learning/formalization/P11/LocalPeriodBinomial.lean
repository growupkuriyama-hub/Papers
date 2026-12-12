import P11.LocalPeriodDegree
import Mathlib.Data.Nat.Choose.Sum

/-! Exact weighted peak used in the 3t-code argument, without
passing to real logarithms or a looser quarter-balanced exponent. -/

namespace P11.FixedTyping.LocalPeriod

def term (t j : ℕ) : ℕ := (3*t).choose j * 2^(3*t-j)

private theorem term_step {t j : ℕ} (hj : j < 3*t) :
    (3*t-j)*term t j = (2*(j+1))*term t (j+1) := by
  have hc := Nat.choose_succ_right_eq (3*t) j
  have hpow : (2:ℕ)^(3*t-j) = 2^(3*t-(j+1))*2 := by
    conv_lhs => rw [show 3*t-j = 3*t-(j+1)+1 by omega,pow_succ]
  unfold term
  rw [hpow]
  calc
    (3*t-j)*((3*t).choose j*(2^(3*t-(j+1))*2)) =
        ((3*t).choose j*(3*t-j))*(2^(3*t-(j+1))*2) := by ring
    _ = _ := by rw [← hc]; ring

private theorem term_increase {t j : ℕ} (hj : j<t) :
    term t j ≤ term t (j+1) := by
  have he := term_step (show j<3*t by omega)
  have h := Nat.mul_le_mul_right (term t j) (show 2*(j+1)≤3*t-j by omega)
  rw [he] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

private theorem term_decrease {t j : ℕ} (hj : j<3*t) (ht : t≤j) :
    term t (j+1) ≤ term t j := by
  have he := term_step hj
  have h := Nat.mul_le_mul_right (term t j) (show 3*t-j≤2*(j+1) by omega)
  rw [he] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem term_peak {t j : ℕ} (hj : j≤3*t) : term t j ≤ term t t := by
  by_cases h : j≤t
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    have rise : ∀ k : ℕ, j+k ≤ t → term t j ≤ term t (j+k) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        exact (ih (by omega)).trans (term_increase (by omega))
    exact (rise k hk.ge).trans_eq (congrArg (term t) hk.symm)
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t≤j by omega)
    have fall : ∀ k : ℕ, t+k ≤ 3*t → term t (t+k) ≤ term t t := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hs := term_decrease (t := t) (j := t+i) (by omega) (by omega)
        simpa only [Nat.add_succ] using hs.trans (ih (by omega))
    exact (congrArg (term t) hk).trans_le (fall k (by omega))

theorem binomial_peak_sum (t : ℕ) :
    27^t ≤ (3*t+1) * 4^t * (3*t).choose t := by
  classical
  have hp : (3:ℕ)^(3*t)=27^t := by rw [pow_mul]; norm_num
  have h₁ : 27^t=∑ j ∈ Finset.range (3*t+1), term t j := by
    simpa only [term,Nat.reduceAdd,one_pow, one_mul,mul_comm ((2:ℕ)^_)] using
      (hp.symm.trans (add_pow (1:ℕ) 2 (3*t)))
  rw [h₁]
  have h₂ : ∑ j ∈ Finset.range (3*t+1), term t j ≤
      ∑ _j ∈ Finset.range (3*t+1), term t t :=
    Finset.sum_le_sum (fun _ hj => term_peak (by have := Finset.mem_range.mp hj; omega))
  refine h₂.trans_eq ?_
  simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,term]
  rw [show 3*t-t=2*t by omega,pow_mul]
  norm_num
  ring

theorem binomial_one_step (t : ℕ) (ht : 0<t) :
    (3*t).choose t ≤ 3*(3*t).choose (t-1) := by
  have h := Nat.choose_succ_right_eq (3*t) (t-1)
  rw [show t-1+1=t by omega,show 3*t-(t-1)=2*t+1 by omega] at h
  have hh := Nat.mul_le_mul_left ((3*t).choose (t-1)) (show 2*t+1≤3*t by omega)
  rw [← h] at hh
  apply Nat.le_of_mul_le_mul_right _ ht
  exact hh.trans_eq (by ring)


/-- Convert the prospective count of compact records into the
exact second inequality expected by `period_arithmetic`. -/
theorem binomial_from_records {t Q C : ℕ} (ht : 0<t)
    (hcount : (3*t).choose (t-1) ≤ C*t^3*Q) :
    27^t ≤ (12*C)*4^t*t^4*Q := by
  calc
    27^t ≤ (3*t+1)*4^t*(3*t).choose t := binomial_peak_sum t
    _ ≤ (4*t)*4^t*(3*(C*t^3*Q)) := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact (binomial_one_step t ht).trans (Nat.mul_le_mul_left 3 hcount)
    _ = (12*C)*4^t*t^4*Q := by ring

/-- Once (t) is maximal eligible, the failure at (t+1) gives
the first inequality expected by `period_arithmetic`. -/
theorem maximal_choice_arithmetic {R P t C : ℕ} (ht : 0<t)
    (hnext : R < C*(3*(t+1))*P*3^(3*(t+1))) :
    R ≤ (162*C)*P*t*27^t := by
  have hp : (3:ℕ)^(3*(t+1)) = 27^t*27 := by rw [pow_mul,pow_succ]; norm_num
  rw [hp] at hnext
  calc
    R ≤ C*(3*(t+1))*P*(27^t*27) := hnext.le
    _ ≤ C*(3*(2*t))*P*(27^t*27) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_left 3 (by omega)
    _ = (162*C)*P*t*27^t := by ring

theorem period_from_counts {R P Q t C C' : ℕ} (ht : 0<t)
    (hnext : R < C*(3*(t+1))*P*3^(3*(t+1)))
    (hcount : (3*t).choose (t-1) ≤ C'*t^3*Q) :
    R ≤ ((162*C)*(12*C')^2*32^9)*P*Q^2 :=
  period_arithmetic (maximal_choice_arithmetic ht hnext) (binomial_from_records ht hcount)

end P11.FixedTyping.LocalPeriod
