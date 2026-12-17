import P11.CountingMachineTime

open P11.Complexity.IndexedMachine
open P11.FixedTyping.LabelledGraph.Stream.Machine

private def choices : List (Choice (Fin 1)) := [.inl false,.inl true,.inr 0]
private def stay (p : Fin 2) (_ : Fin 1) : Fin 2 := p
private def onward (_ : Fin 2) (_ : Fin 1) : Fin 2 := 1
private def edge (d : Fin 2 → Fin 1 → Fin 2) (p q : Fin 2) : Bool := decide (d p 0=q)
private def checkCode (d : Fin 2 → Fin 1 → Fin 2) :=
  layoutCode d (ordinalVertex 0) 0 1 1 2 (edge d) (by decide)
private def initial : Layout 2 (Fin 2) := packControl 2 (start 2 1 (by decide) (by decide))

example : initialRank 2 1+1=26 := rfl
example : search (checkCode stay) choices (initialRank 2 1+1) initial = true := by native_decide
example : search (checkCode onward) choices (initialRank 2 1+1) initial = false := by native_decide

-- The branch cutoff applies even to a prefix that has not produced a result.
example (f : Layout 2 (Fin 2)) : ¬ Live (checkCode stay) initial 26 f := by
  intro h
  have hk := layout_branch_length stay 0 1 1 (edge stay) (by decide) h
  exact (by decide : ¬ (26≤ initialRank 2 1)) hk
