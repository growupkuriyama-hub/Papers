import P13.PhysicalCounting.FlaggedFrameSound

/-! Concrete one-round dispatcher. Each target is considered once.
The nested framed survey reuses the current layer's exact prior
count, and increments the new count iff its predecessor bit is set. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop

structure CountingRoundLayout (C : ℕ) where
  survey : FlaggedSurveyLayout C
  nextCount : Fin C

structure CountingRoundGeometry {C : ℕ} (L : CountingRoundLayout C) (n m b w width : ℕ) : Prop where
  survey : FlaggedScanGeometry L.survey n m b w width
  mode : L.survey.mode=.stutteringNeighbour
  outerCount : ReadOnlySurveyCol L.survey L.nextCount
  different : L.nextCount≠L.survey.target
  sourceReadOnly : ReadOnlySurveyCol L.survey L.survey.scan.source
  depthReadOnly : ReadOnlySurveyCol L.survey L.survey.scan.depth
  priorReadOnly : ReadOnlySurveyCol L.survey L.survey.scan.expected
  countNotConstant : ∀ kv∈L.survey.scan.walk.constants n m b w,kv.1≠L.nextCount
  targetNotConstant : ∀ kv∈L.survey.scan.walk.constants n m b w,kv.1≠L.survey.target
  countNotCaller : L.nextCount∉L.survey.scan.caller

def surveyReturnBlock {C : ℕ} (L : FlaggedSurveyLayout C) : Block 2 2 where
  controls := 12*L.control+1
  source := returningFlaggedSurvey L
  returned p := if AcceptReturn.exit p then some 1 else none

@[simp] theorem survey_return_block_exit {C : ℕ} (L : FlaggedSurveyLayout C) :
    (surveyReturnBlock L).exit=AcceptReturn.exit := by
  funext p
  change (if AcceptReturn.exit p then (some (1 : Fin 2)) else none).isSome=AcceptReturn.exit p
  cases AcceptReturn.exit p <;> rfl

theorem survey_return_block_start {C n : ℕ} (L : FlaggedSurveyLayout C) (b : ℕ) (t : ℕ→Symbol) :
    blockAt (n:=n) (surveyReturnBlock L).source b t=
      mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 b t)) := rfl

def CountingRoundLayout.control {C : ℕ} (L : CountingRoundLayout C) : ℕ :=
  12*L.survey.control+1+Wide.size C

def CountingRoundLayout.block {C : ℕ} (L : CountingRoundLayout C) (p : Fin 8) : Block 2 2 :=
  let e := L.survey.scan.walk.edge
  match p.val with
  | 0 => compareBlock e.zero L.survey.target
  | 1 => arithmeticBlock (decreaseCommand e.zero L.survey.target)
  | 2 => arithmeticBlock ⟨.copy,L.survey.scan.walk.vertexCount,L.survey.scan.remaining,false⟩
  | 3 => arithmeticBlock ⟨.copy,e.zero,L.survey.scan.count,false⟩
  | 4 => arithmeticBlock ⟨.copy,e.zero,L.survey.flag,false⟩
  | 5 => surveyReturnBlock L.survey
  | 6 => compareBlock e.zero L.survey.flag
  | _ => arithmeticBlock (increaseCommand e.zero L.nextCount)

theorem CountingRoundLayout.block_fits {C : ℕ} (L : CountingRoundLayout C) (p : Fin 8) :
    (L.block p).controls≤L.control := by
  fin_cases p <;> simp [CountingRoundLayout.block,CountingRoundLayout.control,
    compareBlock,arithmeticBlock,surveyReturnBlock]

def countingRoundDecision (p : Fin 8) (f : Fin 2) : Option (Fin 8⊕Unit) :=
  match p.val with
  | 0 => if f=0 then some (.inr ()) else some (.inl 1)
  | 1 => if f=0 then some (.inl 2) else none
  | 2 => some (.inl 3)
  | 3 => some (.inl 4)
  | 4 => some (.inl 5)
  | 5 => if f=1 then some (.inl 6) else none
  | 6 => some (.inl (if f=0 then 0 else 7))
  | _ => if f=0 then some (.inl 0) else none

def countingRoundBranch (p : Fin 8) (f : Fin 2)
    (_ : InputSymbol) (_ : Symbol) (_ : Fin 2) : CommandLoop.Jump 8 :=
  match countingRoundDecision p f with
  | none => .reject
  | some (.inr _) => .accept
  | some (.inl q) => .next q .stay .right

def countingRoundDriver {C : ℕ} (L : CountingRoundLayout C) : Driver 8 L.control 2 2 :=
  blocks L.block L.block_fits 0 countingRoundBranch

def returningCountingRound {C : ℕ} (L : CountingRoundLayout C) : Source (8*L.control+1) 2 :=
  AcceptReturn.program (CommandLoop.program (countingRoundDriver L))

end P13.Diagnostics.Indexed.PhysicalAdapter
