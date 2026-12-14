import P13.PhysicalCounting.OrdinalSurveyEdgeTest

/-! Fixed control for the flagged ordinal survey. The target and
one-bit flag are outside the nested walk's scratch. At a hit, store
one; otherwise leave the old flag alone. Accepted count equality
is still checked before returning to an outer round. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop

inductive SurveyTestMode
  | matchingVertex
  | stutteringNeighbour
  deriving DecidableEq

structure FlaggedSurveyLayout (C : ℕ) where
  scan : OrdinalSurveyLayout C
  target : Fin C
  flag : Fin C
  mode : SurveyTestMode

def FlaggedSurveyLayout.control {C : ℕ} (L : FlaggedSurveyLayout C) : ℕ :=
  L.scan.control+(surveyRoundMove L.scan.walk).control

def FlaggedSurveyLayout.block {C : ℕ} (L : FlaggedSurveyLayout C) (p : Fin 12) : Block 2 2 :=
  match p.val with
  | 0 => L.scan.block 0
  | 1 => L.scan.block 1
  | 2 => L.scan.block 2
  | 3 => L.scan.block 3
  | 4 => L.scan.block 4
  | 5 => L.scan.block 5
  | 6 => surveyLoadCandidate L.scan.walk L.target
  | 7 => surveyAlignedBlock (surveyRoundMove L.scan.walk)
  | 8 => compareBlock L.scan.walk.current L.scan.walk.guess
  | 9 => surveySetHitBlock L.scan.walk.edge.one L.flag
  | 10 => L.scan.block 6
  | _ => L.scan.block 7

theorem FlaggedSurveyLayout.block_fits {C : ℕ} (L : FlaggedSurveyLayout C) (p : Fin 12) :
    (L.block p).controls≤L.control := by
  have h (i : Fin 8) : (L.scan.block i).controls ≤ L.control :=
    (L.scan.block_fits i).trans (Nat.le_add_right _ _)
  have hW : Wide.size C≤L.control :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hMove : (surveyRoundMove L.scan.walk).control≤L.control := Nat.le_add_left _ _
  fin_cases p
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact hW
  · exact hMove
  · exact hW
  · exact hW
  · exact h 6
  · exact h 7

def flaggedSurveyBranch (mode : SurveyTestMode) (p : Fin 12) (f : Fin 2)
    (_ : InputSymbol) (_ : Symbol) (a : Fin 2) : CommandLoop.Jump 12 :=
  match p.val with
  | 0 => .next (if f=0 then 11 else 1) .stay .right
  | 1 => if f=0 then .next (if a=0 then 0 else 2) .stay .right else .reject
  | 2 => .next 3 .stay .right
  | 3 => .next 4 .stay .right
  | 4 => .next 5 .stay .right
  | 5 => if f=1 then .next 6 .stay .right else .reject
  | 6 => .next (if mode=.matchingVertex then 8 else 7) .stay .right
  -- The aligned edge move already returns to the first payload position.
  | 7 => .next 8 .stay .stay
  | 8 => .next (if f=0 then 9 else 10) .stay .right
  | 9 => .next 10 .stay .right
  | 10 => if f=0 then .next 0 .stay .right else .reject
  | _ => if f=0 then .accept else .reject

def flaggedSurveyDriver {C : ℕ} (L : FlaggedSurveyLayout C) : Driver 12 L.control 2 2 :=
  blocks L.block L.block_fits 0 (flaggedSurveyBranch L.mode)

def returningFlaggedSurvey {C : ℕ} (L : FlaggedSurveyLayout C) : Source (12*L.control+1) 2 :=
  AcceptReturn.program (CommandLoop.program (flaggedSurveyDriver L))

end P13.Diagnostics.Indexed.PhysicalAdapter
