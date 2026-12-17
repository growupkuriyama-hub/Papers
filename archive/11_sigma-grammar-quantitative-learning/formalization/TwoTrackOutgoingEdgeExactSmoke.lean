import P11.TwoTrackOutgoingEdgeExact
import Mathlib.Tactic.FinCases

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def rows : List (Wide.Row C) := [(· == dim), fun _ => false, fun _ => false]

private def tape (p : ℕ) : Symbol :=
  if p=0 ∨ p=25 then Counter.marker else Counter.payload (p==3)

private theorem tape_rows : Wide.Rows tape 1 rows := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.nil _)))
  all_goals intro p; fin_cases p <;> decide

private def s : Fin 1 := 0
private def acceptGraph (g : Fin 1 → Fin 1 → Bool) : Prop :=
  let input := Wide.graphInput g s s
  let start := encode (mapConfig (CommandLoop.pc (0 : Fin 3)) (entry 0 0 1 tape))
  let M := compile (CommandLoop.program D)
  ∃ w, Within M input 51 start w ∧ read (unboundedStep M input) start w=none

private theorem reduces (A : Fin 1 → Fin 1 → Bool) :
    acceptGraph A ↔ ∃ col : Fin 1, A s col=true :=
  outgoing_edge_iff A s s s 0 0 tape rows (by decide) (by decide) (by decide) (by decide)
    (by decide) tape_rows (by decide)

example : ¬ acceptGraph (fun _ _ => false) := by
  rw [reduces]
  simp

example : acceptGraph (fun _ _ => true) :=
  (reduces _).mpr ⟨0,rfl⟩
