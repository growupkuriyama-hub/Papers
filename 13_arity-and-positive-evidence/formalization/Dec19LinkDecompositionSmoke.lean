import P13.LinkDecomposition

open P13.LinkDecomposition

private def edge (x z : Nat) : Prop := z = x + 1

private def rule {r : Nat} (z : Nat) (_ : Unit) (ys : Fin r → Nat) : Prop :=
  (r = 0 ∧ z = 2) ∨ (r = 1 ∧ ∀ i, ys i = z)

private def applyRule {r : Nat} (_ : Unit) (_ : Fin r → Unit) : Unit := ()

example : ¬ CanRead edge 0 2 := by
  unfold CanRead edge
  decide

example : Fused edge rule applyRule 0 () := by
  have terminal : Explicit edge rule applyRule 2 () :=
    .exactRule (r := 0) () Fin.elim0 Fin.elim0 (.inl ⟨rfl, rfl⟩) (fun i => Fin.elim0 i)
  have middle : Explicit edge rule applyRule 1 () := .jump rfl terminal
  have start : Explicit edge rule applyRule 0 () := .jump rfl middle
  exact explicit_to_fused (fun _ => ()) (fun _ => .inr ⟨rfl, fun _ => rfl⟩) (fun _ v => by cases v; rfl) start

#print axioms P13.LinkDecomposition.fused_to_explicit
#print axioms P13.LinkDecomposition.explicit_to_fused
#print axioms P13.LinkDecomposition.same_derivations
