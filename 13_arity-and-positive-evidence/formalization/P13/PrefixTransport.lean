import P13.SelectedMove

/-! Interfaces for reusing a shorter normalization table after a move. -/
namespace P13

open P11.FixedTyping

variable {A : Type*} [LinearOrder A]

theorem Reduction.put_in_context {cuts : Set (LoopCut A)} {x y : Word A}
    (h : Reduction cuts x y) (p q : Word A) :
    Reduction cuts (p*x*q) (p*y*q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact Relation.ReflTransGen.tail ih (step.put_in_context p q)

theorem Reduction.lex_or_eq {cuts : Set (LoopCut A)} {x y : Word A}
    (h : Reduction cuts x y) :
    y.toList < x.toList ∨ y=x := by
  induction h with
  | refl => exact .inr rfl
  | tail _ step ih =>
    rcases ih with hlt | rfl
    · exact .inl (step.2.trans hlt)
    · exact .inl step.2

theorem Decreasing.then_reduction_strict {cuts : Set (LoopCut A)} {x y z : Word A}
    (h : Decreasing cuts x y) (h' : Reduction cuts y z) :
    z.toList < x.toList :=
  (h'.lex_or_eq).elim (·.trans h.2) (fun he => he.symm ▸ h.2)

theorem Decreasing.then_prefix_reduction {cuts : Set (LoopCut A)}
    {x p q l : Word A} (h : Decreasing cuts x (p*l)) (hp : Reduction cuts p q) :
    Reduction cuts x (q*l) ∧ (q*l).toList < x.toList := by
  have hx : Reduction cuts (p*l) (q*l) := by
    simpa only [one_mul] using hp.put_in_context 1 l
  exact ⟨(Relation.ReflTransGen.single h).trans hx,h.then_reduction_strict hx⟩

end P13
