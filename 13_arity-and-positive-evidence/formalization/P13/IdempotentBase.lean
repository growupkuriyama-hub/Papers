import P13.FactorialPower
import P13.PowerFactor
import Mathlib.Data.Fintype.Prod

/-! Group consecutive copies into a base with idempotent types
for both morphisms. The fewer than one group of unused copies is
charged to a bounded fringe. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.LocalPeriod

variable {A T : Type*} [Semigroup T] [Fintype T]

theorem idempotent_power_type (t : PosWord A →ₙ* T) (a : PosWord A) :
    let m := (Fintype.card T).factorial
    ∃ b : PosWord A, b.val=a.val^m ∧ t b*t b=t b := by
  let m := (Fintype.card T).factorial
  have hp : 0<m := Nat.factorial_pos _
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let b := PosWord.powSucc a k
  have hB : b.val=a.val^m := (PosWord.val_powSucc a k).trans (congrArg (a.val ^ ·) hk.symm)
  have hTy : ((t b : T) : WithOne T)=((t a : T) : WithOne T)^m := by
    rw [←extendTyping_pos t b,hB,map_pow,extendTyping_pos]
  refine ⟨b,hB,WithOne.coe_inj.mp ?_⟩
  rw [WithOne.coe_mul,hTy]
  exact P13.Observation.factorial_idempotent (t a)

theorem idempotent_factor (t : PosWord A →ₙ* T) (a w : PosWord A)
    (N : ℕ) (l r : FreeMonoid A) (h : a.val^N=l*w.val*r) :
    let m := (Fintype.card T).factorial
    ∃ (b : PosWord A) (k : ℕ) (u v : FreeMonoid A),
      b.val=a.val^m ∧ t b*t b=t b ∧
      w.val=u*b.val^k*v ∧ u.length+v.length≤(m+1)*a.val.length := by
  let m := (Fintype.card T).factorial
  have hm : 0<m := Nat.factorial_pos _
  have ha : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hPow (j : ℕ) : FreeMonoid.ofList (powerWord a.val.toList j)=a.val^j := by
    rw [powerWord_ofList,FreeMonoid.ofList_toList]
  have hA : powerWord a.val.toList N=l.toList++w.val.toList++r.toList := by
    have hh := congrArg FreeMonoid.toList ((hPow N).trans h)
    simpa only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul] using hh
  obtain ⟨u,v,n,hWord,hFringe,_⟩ := factor_of_power ha hA
  obtain ⟨b,hB,hTy⟩ := idempotent_power_type t a
  let k := n/m
  let u' := FreeMonoid.ofList u
  let v' := a.val^(n%m)*FreeMonoid.ofList v
  have hDecomp : a.val^n=b.val^k*a.val^(n%m) := by
    rw [hB,←pow_mul,←pow_add,Nat.add_comm,Nat.mod_add_div]
  have hW : w.val=u'*a.val^n*FreeMonoid.ofList v := by
    have hList := congrArg FreeMonoid.ofList hWord
    simpa only [u',FreeMonoid.ofList_append,FreeMonoid.ofList_toList,powerWord_ofList] using hList
  refine ⟨b,k,u',v',hB,hTy,?_ ,?_⟩
  · rw [hW,hDecomp]
    simp only [v',mul_assoc]
  · have hn : n%m≤m-1 := by have h := Nat.mod_lt n hm; omega
    have hProd := Nat.mul_le_mul_right a.val.length hn
    have hh : (m-1)*a.val.length+2*a.val.length=(m+1)*a.val.length := by
      rw [←Nat.add_mul]
      congr 1
      omega
    rw [show v'.length=(n%m)*a.val.length+v.length by
      change ((a.val^(n%m))*FreeMonoid.ofList v).length=_
      rw [←hPow,FreeMonoid.length_mul]
      change (powerWord a.val.toList (n%m)).length+v.length=_
      rw [powerWord_length]; rfl]
    change u.length+((n%m)*a.val.length+v.length)≤(m+1)*a.val.length
    change u.length+v.length≤2*a.val.length at hFringe
    omega

end P13.OneHole
