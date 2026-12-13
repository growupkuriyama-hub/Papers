import P13.AlternatingReplay

/-! Homogeneous adjacent cut blocks with the same two types.
This module verifies their literal alternating replay. Selecting
a homogeneous chain of actual cuts is a separate step. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG
open P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X} [Semigroup T]

namespace ShortChain

def homogeneous (t : PosWord A →ₙ* T) (e f : T) {l r n : ℕ} :
    ShortChain p l r n → Prop
  | .nil _ => True
  | .cons b tail => extendTyping t (FreeMonoid.ofList b.old.factor)=(e : WithOne T) ∧
      extendTyping t (FreeMonoid.ofList b.edit.factor)=(f : WithOne T) ∧ tail.homogeneous t e f

theorem replay_type_odd (t : PosWord A →ₙ* T) (e f : T) {l r n : ℕ}
    (v : ShortChain p l r (2*n+1)) (hv : v.homogeneous t e f) :
    extendTyping t (FreeMonoid.ofList (v.replay false).factor)=
      (e : WithOne T)*((f : WithOne T)*(e : WithOne T))^n := by
  induction n generalizing l r with
  | zero =>
    cases v with
    | cons b rest =>
      cases rest with
      | nil x =>
        simp only [homogeneous] at hv
        simp only [replay,Bool.not_false,Bool.false_eq_true,if_false,ParseChange.factor_append,
          FreeMonoid.ofList_append,map_mul,hv.1,pow_zero,mul_one]
        simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,
          List.drop_take_self,FreeMonoid.ofList_nil,map_one,mul_one]
  | succ n ih =>
    have hM : 2*(n+1)+1=2*n+1+2 := by omega
    cases hM
    cases v with
    | cons b rest =>
      cases rest with
      | cons c tail =>
        have hTail := ih tail hv.2.2.2.2
        simp only [replay,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
          ParseChange.factor_append,FreeMonoid.ofList_append,map_mul,hv.1,hv.2.2.2.1,hTail]
        rw [pow_succ']
        simp only [mul_assoc]

end ShortChain
end P13.OneHole
