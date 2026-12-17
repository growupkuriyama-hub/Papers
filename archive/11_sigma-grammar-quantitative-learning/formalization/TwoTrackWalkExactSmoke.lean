import P11.TwoTrackWalkExact
import Mathlib.Tactic.FinCases

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def row₀ : Wide.Row C := fun p => p==target || p==fuel
private def row₁ : Wide.Row C := fun p => p==dim
private def rowZ : Wide.Row C := fun _ => false
private def ws : List (Wide.Row C) := [row₀,row₁,rowZ,rowZ]
private def bank (p : ℕ) : Symbol :=
  if p=0 ∨ p=33 then Counter.marker
  else Counter.payload ((ws[(p-1)/8]?.getD rowZ) ⟨(p-1)%8,Nat.mod_lt _ (by decide)⟩)

private theorem bank_rows : Wide.Rows bank 1 ws := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.nil _))))
  all_goals intro p; fin_cases p <;> decide

private def s : Fin 2 := 0
private def edge (e : Bool) (x y : Fin 2) : Bool := e && x==0 && y==1
private def accepted (e : Bool) : Prop :=
  let inp := Wide.graphInput (Wide.graphArc (edge e)) s s
  let M := compile (CommandLoop.program walkDriver)
  let start := encode (mapConfig (CommandLoop.pc (0 : Fin 3)) (walkStart 0 0 bank))
  ∃ w, Within M inp 67 start w ∧ read (unboundedStep M inp) start w=none

private theorem reduces (e : Bool) : accepted e ↔ Walk (Wide.graphDelta (edge e)) (1 : Fin 2) 1 0 :=
  compiled_walk_iff (edge e) s s 0 1 0 0 1 bank ws (by decide) bank_rows (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example : accepted true := by
  apply (reduces true).mpr
  exact Walk.move (1 : Fin 2) (.stop 0)

example : ¬ accepted false := by
  intro ha
  obtain ⟨w,hw,_⟩ := (walk_spec _ _ _ _).mp ((reduces false).mp ha)
  have h : ∀ l : List (Fin 2), read (Wide.graphDelta (edge false)) 0 l=0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simpa [read_cons,Wide.graphDelta,edge] using ih
  rw [h] at hw
  contradiction
