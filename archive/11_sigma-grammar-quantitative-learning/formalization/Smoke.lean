import P11

open P11

-- The two-premise rule needs both the seed and the intermediate cell.
-- The self-cycle at 3 remains unproductive.
private def clauses : Finset (Saturation.Clause Nat) :=
  {(0, ∅), (1, {0}), (2, {0, 1}), (3, {3})}

example : Saturation.accepts clauses {0, 1, 2, 3} {2} = true := by decide
example : Saturation.accepts clauses {0, 1, 2, 3} {3} = false := by decide

private def always : TextLearner.Machine Nat :=
  ⟨fun _ => Set.univ, fun _ _ => true, by simp⟩

-- Accepted new data do not cause updates; the first repetition does.
example : always.hyp [1, 2] = ∅ := by decide
example : always.hyp [1, 2, 1] = {1, 2} := by decide
example : always.hyp [1, 2, 1, 3, 3] = {1, 2} := by decide

private def adjacent (a b : Fin 4) : Prop := a.val + 1 = b.val ∧ b.val < 3
private instance : DecidableRel adjacent := fun a b => by unfold adjacent; infer_instance

-- The edges are directed; equivalence also uses symmetry and transitivity.
example : P11.FiniteQuotient.connected Finset.univ adjacent 2 0 = true := by decide
example : P11.FiniteQuotient.connected Finset.univ adjacent 0 3 = false := by decide
example : P11.FiniteQuotient.connected Finset.univ adjacent 3 3 = true := by decide
