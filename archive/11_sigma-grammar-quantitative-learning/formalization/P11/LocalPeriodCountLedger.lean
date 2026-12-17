import P11.LocalPeriodActualCount
import P11.LocalPeriodBinomial

/-! Numerical interface between the actual compact record count
and the local-period bound. The maximum eligible value is chosen
inside a finite initial interval, and the small-R case is explicit. -/

namespace P11.FixedTyping.LocalPeriod

theorem count_budget {N P t E C e c : ℕ} (hP : 0<P) (ht : 0<t)
    (hE : E≤e*P) (hC : C≤c*P) :
    (N*(E+(3*t)*C+1)^2)*(3*t+1)≤(4*(e+3*c+1)^2)*t^3*(N*P^2) := by
  have hEC : E+(3*t)*C+1≤(e+3*c+1)*t*P := by
    have h0 : P≤t*P := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right P ht
    have h₁ : E≤e*(t*P) := hE.trans (Nat.mul_le_mul_left _ h0)
    have h₂ := Nat.mul_le_mul_left (3*t) hC
    have h₃ : 1≤t*P := Nat.mul_pos ht hP
    calc
      _ ≤ e*(t*P)+(3*t)*(c*P)+t*P := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
      _ = _ := by ring
  calc
    _ ≤ (N*((e+3*c+1)*t*P)^2)*(4*t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEC _)) (by omega)
    _ = _ := by ring

/-- The stronger balanced cut gives the central coefficient
directly. This saves the factor three only in this bookkeeping;
the asymptotic exponent is unchanged. -/
theorem period_from_actual_count {R N P t C₀ E C e c : ℕ}
    (hP : 0<P) (ht : 0<t) (hE : E≤e*P) (hC : C≤c*P)
    (hnext : R<C₀*(3*(t+1))*P*3^(3*(t+1)))
    (hcount : (3*t).choose t≤(N*(E+(3*t)*C+1)^2)*(3*t+1)) :
    R≤((162*C₀)*(16*(e+3*c+1)^2)^2*32^9)*P*(N*P^2)^2 := by
  have hh := hcount.trans (count_budget hP ht hE hC)
  have hBin : 27^t≤(16*(e+3*c+1)^2)*4^t*t^4*(N*P^2) := by
    calc
      _ ≤ (3*t+1)*4^t*(3*t).choose t := binomial_peak_sum t
      _ ≤ (4*t)*4^t*((4*(e+3*c+1)^2)*t^3*(N*P^2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hh
      _ = _ := by ring
  exact period_arithmetic (maximal_choice_arithmetic ht hnext) hBin

theorem no_small_period_bound_from_count_family {R N P C₀ e c : ℕ}
    (hN : 0<N) (hP : 0<P) (hConst : 0<C₀)
    (hCount : ∀ t≥2, C₀*(3*t)*P*3^(3*t)≤R →
      ∃ E C, E≤e*P ∧ C≤c*P ∧ (3*t).choose t≤(N*(E+(3*t)*C+1)^2)*(3*t+1)) :
    R≤(C₀*6*3^6+(162*C₀)*(16*(e+3*c+1)^2)^2*32^9)*P*(N*P^2)^2 := by
  let eligible (t : ℕ) := 2≤t ∧ C₀*(3*t)*P*3^(3*t)≤R
  have in_range (t : ℕ) (h : eligible t) : t≤R := by
    have h₀ : t≤3*t := by omega
    have h₁ : 3*t≤C₀*(3*t) := Nat.le_mul_of_pos_left _ hConst
    have h₂ : C₀*(3*t)≤C₀*(3*t)*P := Nat.le_mul_of_pos_right _ hP
    have h₃ : C₀*(3*t)*P≤C₀*(3*t)*P*3^(3*t) := Nat.le_mul_of_pos_right _ (by positivity)
    exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h.2)))
  have hQ : 1≤(N*P^2)^2 := Nat.succ_le_of_lt (by positivity)
  by_cases hex : ∃ t, eligible t
  · classical
    obtain ⟨k,hk⟩ := hex
    let t := Nat.findGreatest eligible R
    have ht : eligible t := Nat.findGreatest_spec (in_range k hk) hk
    have hnext : R<C₀*(3*(t+1))*P*3^(3*(t+1)) := by
      apply lt_of_not_ge
      intro bad
      have h' : eligible (t+1) := ⟨by have := ht.1; omega,bad⟩
      have hh := (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest eligible R=t from rfl)).2.2
      exact hh (Nat.lt_succ_self _) (in_range _ h') h'
    obtain ⟨E,C,hE,hC,hc⟩ := hCount t ht.1 ht.2
    have hB := period_from_actual_count hP (show 0<t by have := ht.1; omega) hE hC hnext hc
    exact hB.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  · have hsmall : R<C₀*6*P*3^6 := by
      apply lt_of_not_ge
      intro bad
      exact hex ⟨2,⟨by decide,bad⟩⟩
    have hB : R≤(C₀*6*3^6)*P := hsmall.le.trans_eq (by ring)
    exact hB.trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_right _ hQ))

end P11.FixedTyping.LocalPeriod
