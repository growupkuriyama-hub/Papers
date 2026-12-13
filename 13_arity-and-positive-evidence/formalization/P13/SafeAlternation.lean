import P13.FactorialPower

/-! The algebraic core of the width contradiction. In a block
chain with the same idempotent before-type and a common after-type,
shorten only the even blocks. Its new value is a lower idempotent
and the independent test still passes. -/
namespace P13.Observation
open P11.FixedTyping

variable {T : Type*} [Semigroup T] [Fintype T]

theorem guarded_alternating_type {M : Type*} [Monoid M] (e f : M) (he : e*e=e) :
    ∀ n, e*(f*e)^n=e*(e*f*e)^n := by
  have hX : (e*f*e)*e=e*f*e := by rw [mul_assoc (e*f),he]
  have hRight (n : ℕ) : (e*(e*f*e)^n)*e=e*(e*f*e)^n := by
    cases n with
    | zero => simpa only [pow_zero,mul_one] using he
    | succ n =>
      rw [pow_succ]
      calc
        _ = e*((e*f*e)^n*((e*f*e)*e)) := by simp only [mul_assoc]
        _ = _ := by rw [hX]
  intro n
  induction n with
  | zero => simp only [pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ,←mul_assoc e,←mul_assoc e,ih]
    calc
      _ = ((e*(e*f*e)^n)*f)*e := (mul_assoc _ _ _).symm
      _ = (((e*(e*f*e)^n)*e)*f)*e := by rw [hRight]
      _ = _ := by simp only [mul_assoc]

theorem factorial_alternating_safe {C : Tests T} {P : Set T}
    (hP : P∈C) (e f : T) (he : e*e=e) (hs : ¬Exposed C e)
    (l r : WithOne T) (h : passes P l r e) :
    let m := (Fintype.card T).factorial
    ∃ k : T, (e : WithOne T)*((f : WithOne T)*(e : WithOne T))^m=(k : WithOne T) ∧
      k*k=k ∧ e*k=k ∧ k*e=k ∧ passes P l r k := by
  let m := (Fintype.card T).factorial
  let x := e*f*e
  have hm : 0<m := Nat.factorial_pos _
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let k := positivePow x j
  have hK : (k : WithOne T)=((x : T) : WithOne T)^m := by
    rw [hj]; exact coe_positivePow x j
  have hE : (e : WithOne T)*(e : WithOne T)=(e : WithOne T) := by
    rw [←WithOne.coe_mul,he]
  have hL : e*x=x := by
    calc
      _ = ((e*e)*f)*e := by simp only [x,mul_assoc]
      _ = _ := by rw [he]
  have hR : x*e=x := by dsimp only [x]; rw [mul_assoc,he]
  have hKL : (e : WithOne T)*(k : WithOne T)=(k : WithOne T) := by
    rw [hK,hj,pow_succ',←mul_assoc,←WithOne.coe_mul,hL]
  have hKR : (k : WithOne T)*(e : WithOne T)=(k : WithOne T) := by
    rw [hK,hj,pow_succ,mul_assoc,←WithOne.coe_mul,hR]
  have hId : k*k=k := WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul,hK]
    exact factorial_idempotent x)
  have hl : e*k=k := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hKL)
  have hr : k*e=k := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hKR)
  refine ⟨k,?_,hId,hl,hr,unexposed_absorbed_change hP he hId hl hr hs l r h⟩
  rw [guarded_alternating_type (e : WithOne T) (f : WithOne T) hE,
    ←WithOne.coe_mul,←WithOne.coe_mul,←hK,hKL]

end P13.Observation
