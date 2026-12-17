import P11.TwoTrackOutgoingReturnExact
import Mathlib.Tactic.FinCases

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def s : Fin 1 := 0
private def rows : List (Wide.Row C) := [(· == dim), fun _ => false, fun _ => false]
private def tape (p : ℕ) : Symbol :=
  if p=0 ∨ p=25 then Counter.marker else Counter.payload (p==3)

private theorem tape_rows : Wide.Rows tape 1 rows := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.nil _)))
  all_goals intro p; fin_cases p <;> decide

private def start : Config (3*Q+1) (Wide.graphSize s s) :=
  mapConfig leftPC (mapConfig (CommandLoop.pc (0 : Fin 3)) (entry 0 0 1 tape))

example (w : List (Fin 2)) (u : Config (3*Q+1) (Wide.graphSize s s))
    (he : FirstExit edgeReturnBlock.source (Wide.graphInput (fun _ _ => true) s s)
      edgeReturnBlock.exit start w u)
    (hs : BoundedTrace edgeReturnBlock.source (Wide.graphInput (fun _ _ => true) s s) 25 start w) :
    ∃ f ws', u=some (some (AcceptReturn.returnPC,Wide.graphDataAt s s s 0,0,f)) ∧
      Wide.Rows f 1 ws' ∧ Counter.value (Wide.column candidate ws')=0 := by
  obtain ⟨j,f,ws',_,hw,_,hv,_,_,hr⟩ := every_arc_return_is_neighbour
    (fun _ _ => true) s s s 0 0 tape rows (by decide) (by decide) (by decide) (by decide)
      (by decide) tape_rows (by decide) he hs
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  exact ⟨f,ws',hr,hw,hv⟩

example (w : List (Fin 2)) (u : Config (3*Q+1) (Wide.graphSize s s))
    (he : FirstExit edgeReturnBlock.source (Wide.graphInput (fun _ _ => false) s s)
      edgeReturnBlock.exit start w u)
    (hs : BoundedTrace edgeReturnBlock.source (Wide.graphInput (fun _ _ => false) s s) 25 start w) : False := by
  obtain ⟨j,_,_,h,_,_,_,_,_,_⟩ := every_arc_return_is_neighbour
    (fun _ _ => false) s s s 0 0 tape rows (by decide) (by decide) (by decide) (by decide)
      (by decide) tape_rows (by decide) he hs
  cases h
