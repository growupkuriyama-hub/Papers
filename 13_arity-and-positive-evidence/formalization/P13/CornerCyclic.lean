import P13.SafeAlternation

import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.EquivFin

/-! If an element in an idempotent corner first attains an
idempotent power at |T|, then all elements of T are its powers
and T itself is a cyclic group with its original multiplication. -/
namespace P13.Observation
open P11.FixedTyping

variable {T : Type*} [Semigroup T] [Fintype T]

private theorem repeat_period {M : Type*} [Monoid M] (x : M) {i d j : ℕ}
    (h : x^i=x^(i+d)) (hj : i≤j) (k : ℕ) : x^(j+k*d)=x^j := by
  have step (r : ℕ) (hr : i≤r) : x^(r+d)=x^r := by
    calc
      x^(r+d) = x^((i+d)+(r-i)) := by congr 1; omega
      _ = x^(i+d)*x^(r-i) := pow_add _ _ _
      _ = x^i*x^(r-i) := by rw [←h]
      _ = x^r := by rw [←pow_add,Nat.add_sub_of_le hr]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,step _ (hj.trans (Nat.le_add_right _ _)),ih]

omit [Fintype T] in
theorem repeat_bounded_exponent (x : T) {i j : ℕ} (hij : i < j)
    (he : positivePow x i=positivePow x j) : ∃ m,0 < m ∧ m≤j ∧
      (x : WithOne T)^m*(x : WithOne T)^m=(x : WithOne T)^m := by
  let d := j-i
  have hD : 0 < d := Nat.sub_pos_of_lt hij
  have hEq : (x : WithOne T)^(i+1)=(x : WithOne T)^(j+1) := by
    simpa only [coe_positivePow] using congrArg (fun y : T => (y : WithOne T)) he
  have hPeriod : (x : WithOne T)^(i+1)=(x : WithOne T)^(i+1+d) := by
    rw [show i+1+d=j+1 by dsimp only [d]; omega]; exact hEq
  let k := i/d+1
  let m := k*d
  have hA : i%d+d*(i/d)=i := Nat.mod_add_div _ _
  have hB : i%d<d := Nat.mod_lt _ hD
  have hM : m=d*(i/d)+d := by
    unfold m k
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i/d) d]
  have hStart : i+1≤m := by omega
  have hIJ : d+i=j := by dsimp only [d]; omega
  have hCap : m≤j := by omega
  have hp := repeat_period (x : WithOne T) hPeriod hStart k
  change (x : WithOne T)^(m+m)=(x : WithOne T)^m at hp
  exact ⟨m,by omega,hCap,(pow_add _ _ _).symm.trans hp⟩

def CompatibleGroup (T : Type*) [S : Semigroup T] : Prop :=
  ∃ C : Group T,C.toSemigroup=S

theorem cyclic_or_short_corner_power (e f : T) (he : e*e=e) :
    CompatibleGroup T ∨ ∃ m,0 < m ∧ m<Fintype.card T ∧
      (((e*f*e : T) : WithOne T)^m)*(((e*f*e : T) : WithOne T)^m)=
        ((e*f*e : T) : WithOne T)^m := by
  classical
  let x := e*f*e
  let n := Fintype.card T
  by_cases H : ∃ m,0 < m ∧ m<n ∧ (x : WithOne T)^m*(x : WithOne T)^m=(x : WithOne T)^m
  · exact .inr H
  apply Or.inl
  let φ (i : Fin n) := positivePow x i.val
  have hInj : Function.Injective φ := by
    have noDup {i j : Fin n} (hlt : i.val < j.val) (heq : φ i=φ j) : False := by
      obtain ⟨m,hm,hj,hId⟩ := repeat_bounded_exponent x hlt heq
      exact H ⟨m,hm,hj.trans_lt j.isLt,hId⟩
    intro i j heq
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact noDup h heq
    · exact noDup h heq.symm
  have hφ : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hInj,by simp [n]⟩).2
  have hL : e*x=x := by simp only [x,←mul_assoc,he]
  have hLeft (i : ℕ) : e*positivePow x i=positivePow x i := by
    induction i with
    | zero => exact hL
    | succ i ih => rw [positivePow,←mul_assoc,ih]
  have eLeft (y : T) : e*y=y := by
    obtain ⟨i,rfl⟩ := hφ y
    exact hLeft i.val
  obtain ⟨i,hi⟩ := hφ e
  have hIpos : 0 < i.val+1 := by omega
  have hId : (x : WithOne T)^(i.val+1)*(x : WithOne T)^(i.val+1)=(x : WithOne T)^(i.val+1) := by
    rw [←coe_positivePow]
    change ((φ i : T) : WithOne T)*((φ i : T) : WithOne T)=((φ i : T) : WithOne T)
    rw [hi,←WithOne.coe_mul,he]
  have hN : i.val+1=n := by
    have hB : i.val < n := i.isLt
    by_contra h
    exact H ⟨i.val+1,hIpos,lt_of_le_of_ne (Nat.succ_le_of_lt hB) h,hId⟩
  have hUnit : (e : WithOne T)=(x : WithOne T)^n := by
    rw [←hN,←coe_positivePow]; exact congrArg (fun a : T => (a : WithOne T)) hi.symm
  have hInv (y : T) : ∃ z : T,z*y=e := by
    obtain ⟨k,rfl⟩ := hφ y
    by_cases hk : k.val+1=n
    · refine ⟨e,(hLeft _).trans ?_⟩
      apply WithOne.coe_inj.mp
      rw [hUnit,show ((φ k : T) : WithOne T)=(x : WithOne T)^(k.val+1) from coe_positivePow x _,hk]
    · let d := n-(k.val+1)
      have hP : 0 < d := by have h := k.isLt; dsimp [d]; omega
      let z := positivePow x (d-1)
      refine ⟨z,?_⟩
      apply WithOne.coe_inj.mp
      rw [WithOne.coe_mul,hUnit]
      change ((positivePow x (d-1) : T) : WithOne T)*((positivePow x k.val : T) : WithOne T)=(x : WithOne T)^n
      rw [coe_positivePow,coe_positivePow,←pow_add]
      congr 1
      dsimp [d] at *
      omega
  letI : One T := ⟨e⟩
  letI : Inv T := ⟨fun y => Classical.choose (hInv y)⟩
  refine ⟨Group.ofLeftAxioms mul_assoc eLeft (fun y => Classical.choose_spec (hInv y)),?_⟩
  rfl

end P13.Observation
