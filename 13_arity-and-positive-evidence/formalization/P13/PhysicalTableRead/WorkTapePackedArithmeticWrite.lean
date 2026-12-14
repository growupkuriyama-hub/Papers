import P13.LogspaceRuntime.WorkTapePacked

/-! A one-bit update on the symbolic packed work tape can be
implemented using only a selected bit and one addition or
subtraction of a power-of-two mask. -/

namespace P11.Complexity.WorkTape

private theorem mod_two_bit (x j : ℕ) : (x.testBit j).toNat=x/2^j%2 := by
  rw [Nat.testBit_to_div_mod]
  have h := Nat.mod_lt (x/2^j) (by decide : 0<2)
  by_cases hh : x/2^j%2=0
  · simp [hh]
  · have hh' : x/2^j%2=1 := by omega
    simp [hh']

private theorem twice_add_bit_high (x : ℕ) (b : Bool) (j : ℕ) :
    (2*x+b.toNat).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have h : (2*x+b.toNat)/2=x := by
    cases b with
    | false => simp
    | true => change (2*x+1)/2=x; omega
  rw [h]

private theorem twice_add_bit_low (x : ℕ) (b : Bool) :
    (2*x+b.toNat).testBit 0=b := by
  rw [Nat.testBit_to_div_mod]
  cases b <;> simp [Nat.mul_add_mod]

private theorem split_at_bit (x j : ℕ) :
    x=2^j*(2*(x/2^j/2)+(x.testBit j).toNat)+x%2^j := by
  have h := Nat.mod_add_div x (2^j)
  have h' := Nat.mod_add_div (x/2^j) 2
  rw [mod_two_bit,show 2*(x/2^j/2)+x/2^j%2=x/2^j by omega]
  omega

private theorem word_with_bit (x j : ℕ) (b : Bool) (i : ℕ) :
    (2^j*(2*(x/2^j/2)+b.toNat)+x%2^j).testBit i =
      if i=j then b else x.testBit i := by
  have hlo := Nat.mod_lt x (Nat.two_pow_pos j)
  rw [Nat.testBit_two_pow_mul_add _ hlo]
  by_cases he : i=j
  · subst i
    rw [if_neg (Nat.lt_irrefl j),Nat.sub_self,twice_add_bit_low,if_pos rfl]
  have hx := congrArg (fun t => t.testBit i) (split_at_bit x j)
  change x.testBit i = (2^j*(2*(x/2^j/2)+(x.testBit j).toNat)+x%2^j).testBit i at hx
  rw [Nat.testBit_two_pow_mul_add _ hlo] at hx
  by_cases hlt : i<j
  · rw [if_pos hlt] at hx ⊢
    rw [if_neg he,←hx]
  · rw [if_neg hlt] at hx ⊢
    rw [if_neg he,hx]
    have hpos : 0 < i-j := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp only [hk,Nat.succ_eq_add_one,twice_add_bit_high]

/-- Equivalent to the single-bit XOR branch of `packedWrite`,
with unchanged values when the desired bit is already present. -/
theorem packed_write_arithmetic {k : ℕ} (x : Fin (2^k)) (j : Fin k) (b : Bool) :
    (packedWrite x j b).val=
      if x.val.testBit j.val=b then x.val
      else if b then x.val+2^j.val else x.val-2^j.val := by
  by_cases hEq : x.val.testBit j.val=b
  · simp [packedWrite,hEq]
  rw [if_neg hEq]
  let y := 2^j.val*(2*(x.val/2^j.val/2)+b.toNat)+x.val%2^j.val
  have hy : (packedWrite x j b).val=y := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold packedWrite
    rw [if_neg hEq]
    change (x.val ^^^ (2^j.val)).testBit i=y.testBit i
    rw [Nat.testBit_xor,word_with_bit]
    by_cases hi : i=j.val
    · subst i
      rw [Nat.testBit_two_pow_self,if_pos rfl]
      cases h : x.val.testBit j.val <;> cases b <;> simp_all
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hi),if_neg hi]
      simp
  rw [hy]
  have hx := split_at_bit x.val j.val
  cases b with
  | false =>
    have hb : x.val.testBit j.val=true := Bool.eq_true_of_not_eq_false hEq
    rw [hb] at hx
    change 2^j.val*(2*(x.val/2^j.val/2))+x.val%2^j.val=x.val-2^j.val
    change x.val=2^j.val*(2*(x.val/2^j.val/2)+1)+x.val%2^j.val at hx
    rw [Nat.mul_add,Nat.mul_one] at hx
    omega
  | true =>
    have hb : x.val.testBit j.val=false := Bool.eq_false_of_not_eq_true hEq
    rw [hb] at hx
    change 2^j.val*(2*(x.val/2^j.val/2)+1)+x.val%2^j.val=x.val+2^j.val
    change x.val=2^j.val*(2*(x.val/2^j.val/2))+x.val%2^j.val at hx
    rw [Nat.mul_add,Nat.mul_one]
    omega

end P11.Complexity.WorkTape
