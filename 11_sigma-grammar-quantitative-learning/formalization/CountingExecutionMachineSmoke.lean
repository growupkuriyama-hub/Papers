import P11.CountingWorkTapeMachine

open P11.Complexity.IndexedMachine
open P11.FixedTyping.LabelledGraph.Stream.Machine

private def choices : List (Choice (Fin 1)) := [.inl false,.inl true,.inr 0]
private def noMove (p : Fin 2) (_ : Fin 1) : Fin 2 := p
private def advance (_ : Fin 2) (_ : Fin 1) : Fin 2 := 1
private def edge (d : Fin 2 → Fin 1 → Fin 2) (p q : Fin 2) : Bool := decide (d p 0=q)

private def check (d : Fin 2 → Fin 1 → Fin 2) (target : Fin 2) : Bool :=
  search (nonreachCode d (ordinalVertex 0) 0 target 2 1 (edge d)) choices 40
    (.inl (.inl (1,0,1)))

-- The target is unreachable in a graph with a reachable self-loop.
example : check noMove 1 = true := by native_decide
-- A branch must not omit a reachable vertex while claiming the same total.
example : check advance 1 = false := by native_decide
-- The start vertex is reachable at depth zero.
example : check noMove 0 = false := by native_decide
-- An exact target check rejects the all-skip branch when the total is one.
example : replay (finalCode noMove (ordinalVertex 0) 0 1 1)
    [.inl false,.inl false,.inl false] (1,.inl (2,0,false)) = none := by decide
-- Guessing a path as part of the scan does not license an impossible endpoint.
example : replay (walkCode noMove) [.inr 0,.inl false] (1,0,1) = none := by decide
