import P11.CountingPackedController

open P11.Complexity.IndexedMachine
open P11.FixedTyping.LabelledGraph.Stream.Machine

private def choices : List (Choice (Fin 1)) := [.inl false,.inl true,.inr 0]
private def stay (p : Fin 2) (_ : Fin 1) : Fin 2 := p
private def onward (_ : Fin 2) (_ : Fin 1) : Fin 2 := 1
private def edge (d : Fin 2 → Fin 1 → Fin 2) (p q : Fin 2) : Bool := decide (d p 0=q)
private def checkCode (d : Fin 2 → Fin 1 → Fin 2) (target : Fin 2) :=
  layoutCode d (ordinalVertex 0) 0 target 1 2 (edge d) (by decide)
private def initial : Layout 2 (Fin 2) := packControl 2 (start 2 1 (by decide) (by decide))

example : search (checkCode stay 1) choices 40 initial = true := by native_decide
example : search (checkCode onward 1) choices 40 initial = false := by native_decide

-- The fields individually fit, but an impossible sum of registers must be rejected.
private def malformed : Layout 2 (Fin 2) := .inl (.inl (2,1,1))
example : checkCode stay 1 malformed (.inl false) = none := rfl

-- The valid initial phase decodes losslessly.
example : unpackControl initial = .inl (.inl (1,0,1)) := rfl
