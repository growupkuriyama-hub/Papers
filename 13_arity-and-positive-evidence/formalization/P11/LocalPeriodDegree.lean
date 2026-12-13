import P11.GeneralExplicitEvidenceDegree

/-! Arithmetic bookkeeping for the revised local-period proof.
This file does not assume the local periodicity lemma has already
been formalized. It isolates the exact inequalities at its end and
the passage from a certified representative bound to evidence size. -/

namespace P11.FixedTyping.LocalPeriod

theorem geometric_ratio (t : ℕ) : t^9*16^t≤32^9*27^t := by
  have improve (u : ℕ) (hu : 32≤u) : 16*(u+1)^9≤27*u^9 := by
    have h : 32*(u+1)≤33*u := by omega
    have hp := Nat.pow_le_pow_left h 9
    have hn : (16 : ℕ)*33^9≤27*32^9 := by decide
    have hh : 32^9*(16*(u+1)^9)≤32^9*(27*u^9) := by
      calc
        32^9*(16*(u+1)^9) = 16*(32*(u+1))^9 := by ring
        _ ≤ 16*(33*u)^9 := Nat.mul_le_mul_left _ hp
        _ = (16*33^9)*u^9 := by ring
        _ ≤ (27*32^9)*u^9 := Nat.mul_le_mul_right _ hn
        _ = 32^9*(27*u^9) := by ring
    exact Nat.le_of_mul_le_mul_left hh (by decide)
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t+1≤32
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left (by decide) _)
    · have hu : 32≤t := by omega
      calc
        (t+1)^9*16^(t+1) = (16*(t+1)^9)*16^t := by rw [pow_succ]; ring
        _ ≤ (27*t^9)*16^t := Nat.mul_le_mul_right _ (improve t hu)
        _ = 27*(t^9*16^t) := by ring
        _ ≤ 27*(32^9*27^t) := Nat.mul_le_mul_left _ ih
        _ = 32^9*27^(t+1) := by rw [pow_succ]; ring

/-- The last line of the local-period estimate, conditional only on
its two preceding quantitative inequalities. -/
theorem period_arithmetic {R P Q t a b : ℕ}
    (hR : R≤a*P*t*27^t)
    (hbin : 27^t≤b*(4^t)*(t^4)*Q) :
    R≤(a*b^2*32^9)*P*Q^2 := by
  have hs := Nat.mul_le_mul hbin hbin
  have hpow : (4:ℕ)^t * 4^t = 16^t := by rw [←mul_pow]; norm_num
  have h₁ : R*27^t≤(a*b^2)*P*Q^2*(t^9*16^t) := by
    calc
      R*27^t ≤ (a*P*t*27^t)*27^t := Nat.mul_le_mul_right _ hR
      _ = (a*P*t)*(27^t*27^t) := by ring
      _ ≤ (a*P*t)*((b*4^t*t^4*Q)*(b*4^t*t^4*Q)) := Nat.mul_le_mul_left _ hs
      _ = (a*b^2)*P*Q^2*(t^9*(4^t*4^t)) := by ring
      _ = (a*b^2)*P*Q^2*(t^9*16^t) := by rw [hpow]
  have h₂ : R*27^t≤((a*b^2*32^9)*P*Q^2)*27^t := by
    calc
      R*27^t ≤ (a*b^2)*P*Q^2*(t^9*16^t) := h₁
      _ ≤ (a*b^2)*P*Q^2*(32^9*27^t) := Nat.mul_le_mul_left _ (geometric_ratio t)
      _ = ((a*b^2*32^9)*P*Q^2)*27^t := by ring
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (by decide))

theorem local_degree_arithmetic {N T Γ n₀ t₀ : ℕ}
    (hN : N≤n₀*Γ) (hT : T≤t₀*Γ^2) :
    let P := N^3*T
    P*(N*P^2)^2≤(n₀^17*t₀^5)*Γ^27 := by
  dsimp only
  calc
    (N^3*T)*(N*(N^3*T)^2)^2 = N^17*T^5 := by ring
    _ ≤ (n₀*Γ)^17*(t₀*Γ^2)^5 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (Nat.pow_le_pow_left hT _)
    _ = (n₀^17*t₀^5)*Γ^27 := by ring

theorem minimal_degree_arithmetic {Γ N T n₀ t₀ a : ℕ}
    (hΓ : 1≤Γ) (hN : N≤n₀*Γ) (hT : T≤t₀*Γ^27) :
    (1+a*N)*T≤((1+a*n₀)*t₀)*Γ^28 := by
  have h : 1+a*N≤(1+a*n₀)*Γ := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact Nat.add_le_add hΓ (Nat.mul_le_mul_left _ hN)
  calc
    (1+a*N)*T ≤ ((1+a*n₀)*Γ)*(t₀*Γ^27) := Nat.mul_le_mul h hT
    _ = ((1+a*n₀)*t₀)*Γ^28 := by ring

end P11.FixedTyping.LocalPeriod
