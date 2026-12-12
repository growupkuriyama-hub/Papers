import P11.TwoTrackRegisterShift

/-! The arithmetic invariant for an eventual literal field extractor.
After discarding high bits, fold consecutive binary carries from
most significant to least significant. -/
namespace P11.Complexity.WorkTape.PowerWord

private theorem bit_as_remainder (x i : ℕ) :
    (x.testBit i).toNat=x/2^i%2 := by
  rw [Nat.testBit_to_div_mod]
  have h := Nat.mod_lt (x/2^i) (by decide : 0<2)
  by_cases hh : x/2^i%2=0
  · simp [hh]
  · have hh' : x/2^i%2=1 := by omega
    simp [hh']

private theorem double_mod_digit (q m d : ℕ) (hm : 0<m) (hd : d<2) :
    (2*q+d)%(2*m)=2*(q%m)+d := by
  have ht : 2*(q%m)+d<2*m := by have := Nat.mod_lt q hm; omega
  have hq : 2*q+d=2*m*(q/m)+(2*(q%m)+d) := by
    have hx := congrArg (fun y : ℕ => 2*y+d) (Nat.mod_add_div q m)
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc,Nat.add_left_comm,Nat.add_comm] using hx.symm
  rw [hq,Nat.mul_add_mod,Nat.mod_eq_of_lt ht]

/-- Appending the next lower carry gives the longer contiguous
slice. The guard on the physical width is used by the controller,
not by this word identity. -/
theorem slice_extend (x j w : ℕ) :
    slice x j (w+1)=2*slice x (j+1) w+(x.testBit j).toNat := by
  simp only [slice,Nat.shiftRight_eq_div_pow, pow_succ]
  rw [←Nat.div_div_eq_div_mul,bit_as_remainder]
  let y := x/2^j
  have hm := Nat.two_pow_pos w
  have hd := Nat.mod_lt y (by decide : 0<2)
  have h : y=2*(y/2)+y%2 := by have := Nat.mod_add_div y 2; omega
  rw [Nat.mul_comm (2^w) 2,show x/2^j=y from rfl]
  calc
    y%(2*2^w)= (2*(y/2)+y%2)%(2*2^w) := congrArg (·%(2*2^w)) h
    _=2*(y/2%2^w)+y%2 := double_mod_digit _ _ _ hm hd

theorem slice_left_shift_state (x w d : ℕ) :
    ((2^d*x)%2^w)*2%2^w=(2^(d+1)*x)%2^w := by
  rw [Nat.mul_mod (2^d*x%2^w) 2 (2^w),Nat.mod_mod,←Nat.mul_mod,pow_succ]
  congr 1
  ring

/-- Which original bit is carried out after discarding d high
digits, provided at least one digit remains in the logical scan. -/
theorem slice_scan_carry (x w d : ℕ) (hd : d<w) :
    (((2^d*x)%2^w).testBit (w-1))=x.testBit (w-1-d) := by
  rw [Nat.testBit_mod_two_pow]
  have hw : w-1<w := by omega
  simp only [decide_eq_true hw,Bool.true_and]
  rw [show 2^d*x= x<<<d by simp [Nat.shiftLeft_eq,Nat.mul_comm]]
  rw [Nat.testBit_shiftLeft]
  simp [show d≤w-1 by omega]

def carryPrefix (x w dropped : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 2*carryPrefix x w dropped r +
      (((2^(dropped+r)*x)%2^w).testBit (w-1)).toNat

/-- A complete high-to-low scan with a skipped prefix, stated without
a hidden bit array. It includes an empty field. -/
theorem carry_prefix_slice (x w dropped width : ℕ) (h : dropped+width≤w) :
    carryPrefix x w dropped width=slice x (w-dropped-width) width := by
  induction width with
  | zero => simp [carryPrefix,slice,Nat.mod_one]
  | succ t ih =>
    have hd : dropped+t<w := by omega
    let j := w-dropped-(t+1)
    have hj : w-1-(dropped+t)=j := by dsimp [j]; omega
    have hp : w-dropped-t=j+1 := by dsimp [j]; omega
    simp only [carryPrefix,slice_scan_carry x w (dropped+t) hd,
      ih (by omega : dropped+t≤w),hj,hp]
    exact (slice_extend x j t).symm

end P11.Complexity.WorkTape.PowerWord
