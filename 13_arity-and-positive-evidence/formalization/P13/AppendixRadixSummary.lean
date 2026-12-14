import P13.AppendixRadixThickness
import P13.LowerExponentialDominates

/-! Appendix A.7 with the independent test applied to the actual grammar.
The last theorem quantifies over every proposed smaller thickness degree,
even if the multiplying presentation-size polynomial depends on the typing. -/
namespace P13.AppendixRadix
open P11.FixedTyping P13.Observation P13.OriginalThickness

local instance (priority := high) (D : ℕ) : Mul (Fin (D+1)) := (chainSemigroup D).toMul
local instance (D : ℕ) : Semigroup (Fin (D+1)) := chainSemigroup D
local instance : Semigroup Bool := P13.AppendixBinary.orSemigroup

theorem grammar_promised (D n : ℕ) : SubOne (grammar D n).lang (typing D) := by
  rw [grammar_exact]
  exact promised D (radix n) ((by decide : 0 < 1).trans (positive_radix n))

theorem passing_singleton (D n : ℕ) : (pure D (radix n)).length = 2^((D+1)*(n+1)) ∧
    {w : Word (Letter D) | ∃ p : PosWord (Letter D), p.val = w ∧
      w ∈ (grammar D n).lang ∧ passes ({false} : Set Bool) 1 1 (flagged D p)}
        = {pure D (radix n)} := by
  refine ⟨?_,?_⟩
  · rw [pure_length,radix,←pow_mul,Nat.mul_comm]
  · ext w
    constructor
    · rintro ⟨p,rfl,hw,ht⟩
      rw [grammar_exact] at hw
      exact unique_passing hw (Set.mem_singleton_iff.mp (passes_empty.mp ht))
    · intro hw
      have he : w=pure D (radix n) := hw
      subst w
      have hPos : 0 < (pure D (radix n)).length := by
        rw [pure_length]
        exact Nat.pow_pos ((by decide : 0 < 1).trans (positive_radix n))
      have hNe : pure D (radix n) ≠ 1 := by
        intro h
        rw [h] at hPos
        exact Nat.lt_irrefl 0 hPos
      refine ⟨⟨_,hNe⟩,rfl,?_,?_⟩
      · rw [grammar_exact]
        exact pure_mem D (radix n)
      · apply passes_empty.mpr
        change (List.replicate ((radix n)^(D+1)) (0 : Letter D)).any
          (fun i => decide (i ≠ 0)) = false
        simp

theorem no_smaller_thickness_degree (D C p e : ℕ) (he : e < D+1) :
    ∃ n, C*(size D n)^p*((D+1)*radix n)^e < (pure D (radix n)).length := by
  obtain ⟨n,hn,hb⟩ :=
    P13.Lower.exists_exponential_beats_monomial (C*(26*(D+1))^p*(D+1)^e) p
  refine ⟨n,?_⟩
  have hs : size D n ≤ 26*(D+1)*n :=
    (grammar_size D n).trans (by
      calc
        _ ≤ 13*(D+1)*(2*n) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring)
  have hk : 2^n ≤ radix n := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hp : 0 < (radix n)^e := Nat.pow_pos ((by decide : 0 < 1).trans (positive_radix n))
  calc
    _ ≤ C*(26*(D+1)*n)^p*((D+1)*radix n)^e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    _ = ((C*(26*(D+1))^p*(D+1)^e)*n^p)*(radix n)^e := by simp only [mul_pow]; ring
    _ < 2^n*(radix n)^e := Nat.mul_lt_mul_of_pos_right hb hp
    _ ≤ (radix n)^(e+1) := by
      rw [pow_succ,Nat.mul_comm ((radix n)^e)]
      exact Nat.mul_le_mul_right _ hk
    _ ≤ _ := by
      rw [pure_length]
      exact Nat.pow_le_pow_right ((by decide : 0 < 1).trans (positive_radix n)) he

end P13.AppendixRadix
