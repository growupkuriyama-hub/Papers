import P13.Observation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! The exact exponent |T|! in the safe-ideal width argument.
Pigeonholing positive powers (not the adjoined identity) gives the
cardinality of T rather than |T|+1 in the bound. -/
namespace P13.Observation
open P11.FixedTyping

variable {T : Type*} [Semigroup T]

def positivePow (x : T) : ℕ → T
  | 0 => x
  | j+1 => positivePow x j*x

theorem coe_positivePow (x : T) (j : ℕ) :
    ((positivePow x j : T) : WithOne T)=(x : WithOne T)^(j+1) := by
  induction j with
  | zero => simp [positivePow]
  | succ j ih => rw [positivePow,WithOne.coe_mul,ih]; rfl

private theorem repeat_right {M : Type*} [Monoid M] (x : M) {i d : ℕ}
    (h : x^i=x^(i+d)) {m : ℕ} (hm : i≤m) (k : ℕ) :
    x^(m+k*d)=x^m := by
  have one_step (j : ℕ) (hj : i≤j) : x^(j+d)=x^j := by
    calc
      x^(j+d) = x^((i+d)+(j-i)) := by congr 1; omega
      _ = x^(i+d)*x^(j-i) := pow_add _ _ _
      _ = x^i*x^(j-i) := by rw [←h]
      _ = x^j := by rw [←pow_add,Nat.add_sub_of_le hj]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,one_step _ (hm.trans (Nat.le_add_right _ _)),ih]

theorem factorial_idempotent [Fintype T] (x : T) :
    let m := (Fintype.card T).factorial
    (x : WithOne T)^m*(x : WithOne T)^m=(x : WithOne T)^m := by
  classical
  let n := Fintype.card T
  let m := n.factorial
  let f (i : Fin (n+1)) := positivePow x i.val
  have h₁ : Fintype.card T<Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f h₁
  wlog hlt : i.val<j.val generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  have hEq : (x : WithOne T)^(i.val+1)=(x : WithOne T)^(j.val+1) := by
    simpa only [f,coe_positivePow] using congrArg (fun y : T => (y : WithOne T)) he
  let d := j.val-i.val
  have hD : 0<d := Nat.sub_pos_of_lt hlt
  have hdv : d ∣ m := Nat.dvd_factorial hD (by have hj := j.isLt; dsimp only [d]; omega)
  obtain ⟨k,hk⟩ := hdv
  have hPeriod : (x : WithOne T)^(i.val+1)=(x : WithOne T)^(i.val+1+d) := by
    rw [show i.val+1+d=j.val+1 by dsimp only [d]; omega]; exact hEq
  have hm : i.val+1≤m := by
    calc
      _ ≤ n := by have hj := j.isLt; omega
      _ ≤ _ := Nat.self_le_factorial n
  have hp := repeat_right (x : WithOne T) hPeriod hm k
  rw [Nat.mul_comm k d,←hk] at hp
  exact (pow_add _ _ _).symm.trans hp

theorem unexposed_absorbed_change {C : Tests T} {P : Set T} {e k : T}
    (hC : P∈C) (he : e*e=e) (hk : k*k=k) (hl : e*k=k) (hr : k*e=k)
    (hsafe : ¬Exposed C e) (l r : WithOne T) (hp : passes P l r e) :
    passes P l r k := by
  by_cases heq : k=e
  · simpa only [heq] using hp
  · by_contra h
    exact hsafe ⟨he,k,⟨hk,heq,hl,hr⟩,P,hC,l,r,hp,h⟩

end P13.Observation
