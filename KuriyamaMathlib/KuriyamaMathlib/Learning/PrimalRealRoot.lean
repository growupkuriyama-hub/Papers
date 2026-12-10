import KuriyamaMathlib.Learning.PrimalSharpConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The real-valued root form of manuscript cor:primal-data.
Keep the arithmetic bridge independent of the learning algorithm. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1

theorem deletion_bound_positive (n : Nat) (hn : 2 ≤ n) :
    n + 6 ≤ 3 * 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have hh := ih h
      rw [pow_succ]
      omega
    · have he : n = 1 := by omega
      subst n
      decide

theorem primal_real_root_of_sharp (n r k d : Nat) (hn : 2 ≤ n)
    (h : 3*2^n-n-5 ≤ (d+r)*d^(2*k+1)) :
    ((3 * (2 : ℝ)^n - (n : ℝ) - 5) / ((r : ℝ)+1)) ^
      (1 / ((2 : ℝ)*(k : ℝ)+2)) ≤ (d : ℝ) := by
  have hp := deletion_bound_positive n hn
  have hd : 1 ≤ d := by
    by_contra hbad
    have he : d = 0 := by omega
    subst d
    simp at h
    omega
  have hpol := h.trans (primal_sharp_polynomial_bound d r k hd)
  have hnsub : n ≤ 3*2^n := by omega
  have h5 : 5 ≤ 3*2^n-n := by omega
  have hreal : 3 * (2 : ℝ)^n - (n : ℝ) - 5 ≤
      ((r : ℝ)+1) * (d : ℝ)^(2*k+2) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hpol
    push_cast [Nat.cast_sub h5, Nat.cast_sub hnsub] at hc
    exact hc
  have hden : 0 < (r : ℝ)+1 := by positivity
  have hnum : 0 ≤ 3 * (2 : ℝ)^n - (n : ℝ) - 5 := by
    have hh : (n : ℝ)+6 ≤ 3 * (2 : ℝ)^n := by exact_mod_cast hp
    linarith
  have hq : (3 * (2 : ℝ)^n - (n : ℝ) - 5) / ((r : ℝ)+1) ≤
      (d : ℝ)^(2*k+2) := (div_le_iff₀ hden).mpr (by simpa [mul_comm] using hreal)
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have he : 0 < (2 : ℝ)*(k : ℝ)+2 := by positivity
  have hh := Real.rpow_le_rpow (div_nonneg hnum hden.le) hq
    (show 0 ≤ 1 / ((2 : ℝ)*(k : ℝ)+2) by positivity)
  have hr : ((d : ℝ)^(2*k+2 : Nat)) ^ (1 / ((2 : ℝ)*(k : ℝ)+2)) = (d : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
    have heq : ((2*k+2 : Nat) : ℝ) * (1 / ((2 : ℝ)*(k : ℝ)+2)) = 1 := by
      push_cast
      field_simp
    rw [heq, Real.rpow_one]
  rwa [hr] at hh

theorem primal_convergence_real_root {M : Type*}
    (D : Nat → Finset (Word Letter)) (n r k i : Nat)
    (hn : 2 ≤ n) (hk : 1 ≤ k)
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage n)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ deletedLanguage n, ∃ t ≥ i+1, w ∈ D t)
    (hs : PrimalStabilizes D (deletedLanguage n) r k obs e mul i) :
    ((3 * (2 : ℝ)^n - (n : ℝ) - 5) / ((r : ℝ)+1)) ^
      (1 / ((2 : ℝ)*(k : ℝ)+2)) ≤ (sampleSize (D i) : ℝ) :=
  primal_real_root_of_sharp n r k _ hn
    (primal_convergence_sharp_bound D n r k i hn hk obs e mul hnil happend hD hm hcover hs)

end KuriyamaMathlib.BracketedDoubling
