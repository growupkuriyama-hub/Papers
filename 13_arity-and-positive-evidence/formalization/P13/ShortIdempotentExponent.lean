import P13.SafeAlternation

/-! The safe-width witness needs an exponent for one corner element,
not a common exponent for the whole semigroup. One positive
idempotent power always occurs within the first |T| powers. -/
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

theorem small_idempotent_exponent (x : T) :
    ∃ m,0 < m ∧ m≤Fintype.card T ∧
      (x : WithOne T)^m*(x : WithOne T)^m=(x : WithOne T)^m := by
  classical
  let n := Fintype.card T
  let f (i : Fin (n+1)) := positivePow x i.val
  have hlt : Fintype.card T<Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hLess : i.val<j.val generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hLess)
      (fun h => hne (Fin.ext h.symm)))
  let d := j.val-i.val
  have hD : 0 < d := Nat.sub_pos_of_lt hLess
  have hEq : (x : WithOne T)^(i.val+1)=(x : WithOne T)^(j.val+1) := by
    simpa only [f,coe_positivePow] using congrArg (fun y : T => (y : WithOne T)) he
  have hPeriod : (x : WithOne T)^(i.val+1)=(x : WithOne T)^(i.val+1+d) := by
    rw [show i.val+1+d=j.val+1 by dsimp only [d]; omega]; exact hEq
  let k := i.val/d+1
  let m := k*d
  have hA : i.val%d+d*(i.val/d)=i.val := Nat.mod_add_div _ _
  have hB : i.val%d<d := Nat.mod_lt _ hD
  have hM : m=d*(i.val/d)+d := by
    unfold m k
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i.val/d) d]
  have hStart : i.val+1≤m := by omega
  have hIJ : d+i.val=j.val := by dsimp only [d]; omega
  have hCap : m≤n := by have hJ := j.isLt; omega
  have hp := repeat_period (x : WithOne T) hPeriod hStart k
  change (x : WithOne T)^(m+m)=(x : WithOne T)^m at hp
  exact ⟨m,by omega,hCap,(pow_add _ _ _).symm.trans hp⟩

omit [Fintype T] in
theorem alternating_safe_at {C : Tests T} {P : Set T}
    (hP : P∈C) (e f : T) (he : e*e=e) (hs : ¬Exposed C e)
    (l r : WithOne T) (h : passes P l r e) (m : ℕ) (hm : 0 < m)
    (hSmall : ((e*f*e : T) : WithOne T)^m*((e*f*e : T) : WithOne T)^m=
      ((e*f*e : T) : WithOne T)^m) :
    ∃ k : T, (e : WithOne T)*((f : WithOne T)*(e : WithOne T))^m=(k : WithOne T) ∧
      k*k=k ∧ e*k=k ∧ k*e=k ∧ passes P l r k := by
  let x := e*f*e
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let k := positivePow x j
  have hK : (k : WithOne T)=(x : WithOne T)^m := by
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
  have hId : k*k=k := WithOne.coe_inj.mp (by rwa [WithOne.coe_mul,hK])
  have hl : e*k=k := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hKL)
  have hr : k*e=k := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hKR)
  refine ⟨k,?_,hId,hl,hr,unexposed_absorbed_change hP he hId hl hr hs l r h⟩
  rw [guarded_alternating_type (e : WithOne T) (f : WithOne T) hE,
    ←WithOne.coe_mul,←WithOne.coe_mul,←hK,hKL]

theorem small_alternating_safe {C : Tests T} {P : Set T}
    (hP : P∈C) (e f : T) (he : e*e=e) (hs : ¬Exposed C e)
    (l r : WithOne T) (h : passes P l r e) :
    ∃ m,0 < m ∧ m≤Fintype.card T ∧
      ∃ k : T, (e : WithOne T)*((f : WithOne T)*(e : WithOne T))^m=(k : WithOne T) ∧
        k*k=k ∧ e*k=k ∧ k*e=k ∧ passes P l r k := by
  obtain ⟨m,hm,hSize,hSmall⟩ := small_idempotent_exponent (e*f*e)
  exact ⟨m,hm,hSize,alternating_safe_at hP e f he hs l r h m hm hSmall⟩

end P13.Observation
