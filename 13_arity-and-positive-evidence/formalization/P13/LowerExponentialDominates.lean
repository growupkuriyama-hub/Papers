import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! A concrete natural depth at which the exponential bound
beats any fixed coefficient and degree; no asymptotic axiom. -/
namespace P13.Lower

theorem exists_exponential_beats_monomial (C d : ℕ) : ∃ n>0, C*n^d<2^n := by
  let r := d+1
  let m := C*2^d*r.factorial+d+1
  let n := 2*m
  have hm : 0<m := by dsimp only [m]; omega
  have hn : 0<n := Nat.mul_pos (by decide) hm
  have hFloor : m ≤ n+1-r := by dsimp only [n,r,m]; omega
  have hSmall : r.factorial*(C*n^d)<m^r := by
    have hC : C*2^d*r.factorial<m := by dsimp only [m]; omega
    have he : r.factorial*(C*n^d)=(C*2^d*r.factorial)*m^d := by
      dsimp only [n]
      rw [mul_pow]
      ring
    rw [he,show m^r=m*m^d from pow_succ' _ _]
    exact Nat.mul_lt_mul_of_pos_right hC (pow_pos hm _)
  have hBig : m^r ≤ r.factorial*n.choose r := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left hFloor _).trans (Nat.pow_sub_le_descFactorial n r)
  have hChoose : C*n^d<n.choose r := Nat.lt_of_mul_lt_mul_left (hSmall.trans_le hBig)
  exact ⟨n,hn,hChoose.trans (Nat.choose_le_two_pow n r hn)⟩

end P13.Lower
