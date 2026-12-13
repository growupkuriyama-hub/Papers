import P11.CFGTransducerProduct
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-! Linear bounds in the raw rule inventory for a fixed transducer.
Deleted-child rules are charged to their original binary rule, the
three states, and the direction of the deletion. -/

namespace P11.FixedTyping.LetterTransducer.Product

variable {N Q A B : Type*} {G : BinaryCFG N A} {F : LetterTransducer Q A B}

abbrev TermRules (G : BinaryCFG N A) := {r : N×A // G.terminal r.1 r.2}
abbrev UnitRules (G : BinaryCFG N A) := {r : N×N // G.single r.1 r.2}
abbrev ForkRules (G : BinaryCFG N A) := {r : N×N×N // G.pair r.1 r.2.1 r.2.2}

private theorem card_cover {C R : Type*} [Finite C] {p : R → Prop} (f : C → R)
    (h : ∀ r : {r // p r}, ∃ c, f c=r.val) : Nat.card {r // p r}≤Nat.card C := by
  classical
  choose g hg using h
  apply Nat.card_le_card_of_injective g
  intro x y he
  apply Subtype.ext
  rw [← hg x,← hg y,he]

theorem term_rule_bound [Finite N] [Finite Q] [Finite A] [Finite B] :
    Nat.card (TermRules (grammar G F)) ≤ Nat.card (TermRules G)*Nat.card Q^2*Nat.card B := by
  let C := TermRules G × Q × Q × B
  letI : Finite C := by dsimp only [C]; infer_instance
  let f : C → (Cell N Q × B) := fun (r,s,t,b) => ((r.val.1,s,t),b)
  have h := card_cover (p:=fun r => (grammar G F).terminal r.1 r.2) f (by
    rintro ⟨⟨⟨X,s,t⟩,b⟩,⟨a,ha,_⟩⟩
    exact ⟨(⟨(X,a),ha⟩,s,t,b),rfl⟩)
  simpa only [C,Nat.card_prod,pow_two,Nat.mul_assoc] using h

theorem fork_rule_bound [Finite N] [Finite Q] :
    Nat.card (ForkRules (grammar G F)) ≤ Nat.card (ForkRules G)*Nat.card Q^3 := by
  let C := ForkRules G × Q × Q × Q
  letI : Finite C := by dsimp only [C]; infer_instance
  let f : C → (Cell N Q × Cell N Q × Cell N Q) :=
    fun (r,s,m,t) => ((r.val.1,s,t),(r.val.2.1,s,m),(r.val.2.2,m,t))
  have h := card_cover (p:=fun r => (grammar G F).pair r.1 r.2.1 r.2.2) f (by
    rintro ⟨⟨x,y,z⟩,hr⟩
    cases hr with
    | @raw X Y Z s m t hr => exact ⟨(⟨(X,Y,Z),hr⟩,s,m,t),rfl⟩)
  simpa only [C,Nat.card_prod,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h

theorem unit_rule_bound [Finite N] [Finite Q] :
    Nat.card (UnitRules (grammar G F)) ≤
      Nat.card (UnitRules G)*Nat.card Q^2 + 2*Nat.card (ForkRules G)*Nat.card Q^3 := by
  let C := (UnitRules G × Q × Q) ⊕ (ForkRules G × Q × Q × Q × Bool)
  letI : Finite C := by dsimp only [C]; infer_instance
  let f : C → (Cell N Q × Cell N Q)
    | .inl (r,s,t) => ((r.val.1,s,t),(r.val.2,s,t))
    | .inr (r,s,m,t,true) => ((r.val.1,s,t),(r.val.2.1,s,m))
    | .inr (r,s,m,t,false) => ((r.val.1,s,t),(r.val.2.2,m,t))
  have h := card_cover (p:=fun r => (grammar G F).single r.1 r.2) f (by
    rintro ⟨⟨x,y⟩,hr⟩
    cases hr with
    | @raw X Y s t hr => exact ⟨.inl (⟨(X,Y),hr⟩,s,t),rfl⟩
    | @keepLeft X Y Z s m t hr _ => exact ⟨.inr (⟨(X,Y,Z),hr⟩,s,m,t,true),rfl⟩
    | @keepRight X Y Z s m t hr _ => exact ⟨.inr (⟨(X,Y,Z),hr⟩,s,m,t,false),rfl⟩)
  have hb : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
  simp only [C,Nat.card_sum,Nat.card_prod,pow_succ,pow_zero,one_mul,hb] at h ⊢
  exact h.trans_eq (by ac_rfl)

end P11.FixedTyping.LetterTransducer.Product
