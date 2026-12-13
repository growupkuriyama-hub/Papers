import P13.DiagonalSourceReplay
import P13.DiagonalBatchTypes
import P13.ShortestPowerSlot

/-! Give the common batch replacement its positive word and
exact absorbed idempotent type. This is independent of which
full batch supplies the proof of strict shortening. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A S : Type*} [Semigroup S] [Fintype S]

theorem diagonal_collected_name (s : PosWord A →ₙ* S) (a z : PosWord A) (d w : ℕ)
    (hw : w≤d) (hShort : z.val.length<w*a.val.length)
    (hL : s a*s z=s z) (hR : s z*s a=s z) :
    let m := (Fintype.card S).factorial
    ∃ Z : PosWord A, Z.val=(z.val*a.val^(d-w))^m ∧
      Z.val.length<m*d*a.val.length ∧
      s Z*s Z=s Z ∧ s a*s Z=s Z ∧ s Z*s a=s Z := by
  let m := (Fintype.card S).factorial
  have hm : 0<m := Nat.factorial_pos _
  let u := z.val*a.val^(d-w)
  have hu : 0<u.length := by
    rw [FreeMonoid.length_mul]
    have h := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr z.property)
    omega
  have hne : u^m≠1 := by
    intro h
    have he := congrArg FreeMonoid.length h
    rw [word_length_pow,FreeMonoid.length_one] at he
    exact (Nat.ne_of_gt (Nat.mul_pos hm hu)) he
  let Z : PosWord A := ⟨u^m,hne⟩
  have hSz : extendTyping s u=(s z : WithOne S) := by
    change extendTyping s (z.val*a.val^(d-w))=_
    rw [map_mul,map_pow,extendTyping_pos,extendTyping_pos]
    exact absorbed_pow_right (by rw [←WithOne.coe_mul,hR]) _
  have hType : (s Z : WithOne S)=(s z : WithOne S)^m := by
    rw [←extendTyping_pos s Z]
    change extendTyping s (u^m)=_
    rw [map_pow,hSz]
  have hLen : Z.val.length<m*d*a.val.length := by
    have hU : u.length<d*a.val.length := by
      change (z.val*a.val^(d-w)).length<_
      rw [FreeMonoid.length_mul,word_length_pow]
      rw [show d*a.val.length=w*a.val.length+(d-w)*a.val.length by rw [←Nat.add_mul,Nat.add_sub_of_le hw]]
      exact Nat.add_lt_add_right hShort _
    change (u^m).length<m*d*a.val.length
    rw [word_length_pow,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hU hm
  refine ⟨Z,rfl,hLen,?_,?_,?_⟩
  · apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hType]
    exact factorial_idempotent (s z)
  · apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hType]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hj,pow_succ',←mul_assoc,←WithOne.coe_mul,hL]
  · apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul,hType]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hj,pow_succ,mul_assoc,←WithOne.coe_mul,hR]

end P13.OneHole
