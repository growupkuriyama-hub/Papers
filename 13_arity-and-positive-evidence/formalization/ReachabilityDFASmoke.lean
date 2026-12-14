import P13.PhysicalCounting.ReachabilityDFA

open P13.Diagnostics P13.Diagnostics.ReachabilityDFA

private def e (p a : Fin 2) : Bool := decide (p=0 ∧ a=1)
private def noEdges (_ _ : Fin 2) : Bool := false

example : FleischerJack.accepted (step e) (live 0) (final 1) :=
  (accepts_iff_reach e 0 1).mpr (.single (by decide))

example : ¬FleischerJack.accepted (step noEdges) (live 0) (final 1) := by
  intro h
  have hReach := (accepts_iff_reach noEdges 0 1).mp h
  cases hReach with
  | tail _ ht => exact Bool.noConfusion ht

-- Acceptance of the empty word is preserved, even with no edges.
example : FleischerJack.accepted (step noEdges) (live 0) (final 0) :=
  ⟨[],rfl⟩
