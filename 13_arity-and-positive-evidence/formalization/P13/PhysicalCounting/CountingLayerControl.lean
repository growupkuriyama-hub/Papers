import P13.PhysicalCounting.CountingRoundFrame

/-! A concrete prepared depth loop. A round consumes one unit of
depth fuel; the next cardinality is copied into the old-count slot
and the round is armed again. With no fuel left, a matching-vertex
survey tests the sink against the certified final layer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop

structure CountingLayerLayout (C : ℕ) where
  round : CountingRoundLayout C
  fuel : Fin C
  sink : Fin C

def CountingLayerLayout.finalScan {C : ℕ} (L : CountingLayerLayout C) : FlaggedSurveyLayout C :=
  {L.round.survey with mode := .matchingVertex}

theorem CountingLayerLayout.finalGeometry {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingRoundGeometry L.round n m b w width) :
    FlaggedScanGeometry L.finalScan n m b w width :=
  ⟨G.survey.scan,G.survey.targetSafe,G.survey.flagSafe,G.survey.targetOutside,G.survey.flagOutside,
    G.survey.targetNeFlag,G.survey.constantsAside⟩

structure CountingLayerGeometry {C : ℕ} (L : CountingLayerLayout C) (n m b w width : ℕ) : Prop where
  round : CountingRoundGeometry L.round n m b w width
  fuelKeeps : ReadOnlyRoundCol L.round L.fuel
  sinkKeeps : ReadOnlyRoundCol L.round L.sink
  distinctWrites : [L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,
    L.round.survey.target,L.round.nextCount].Nodup
  sourceOther : L.round.survey.scan.source∉[L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,
    L.round.survey.target,L.round.nextCount]
  sinkOther : L.sink∉[L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,
    L.round.survey.target,L.round.nextCount]
  constantsOther : ∀ kv∈L.round.survey.scan.walk.constants n m b w,kv.1∉
    [L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,L.round.survey.target,L.round.nextCount]

def roundReturnBlock {C : ℕ} (L : CountingRoundLayout C) : Block 2 2 where
  controls := 8*L.control+1
  source := returningCountingRound L
  returned p := if AcceptReturn.exit p then some 1 else none

@[simp] theorem round_return_block_exit {C : ℕ} (L : CountingRoundLayout C) :
    (roundReturnBlock L).exit=AcceptReturn.exit := by
  funext p
  change (if AcceptReturn.exit p then (some (1 : Fin 2)) else none).isSome=AcceptReturn.exit p
  cases AcceptReturn.exit p <;> rfl

theorem round_return_block_start {C n : ℕ} (L : CountingRoundLayout C) (b : ℕ) (t : ℕ→Symbol) :
    blockAt (n:=n) (roundReturnBlock L).source b t=
      mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 b t)) := rfl

def CountingLayerLayout.control {C : ℕ} (L : CountingLayerLayout C) : ℕ :=
  (8*L.round.control+1) + (12*L.finalScan.control+1) + Wide.size C

def CountingLayerLayout.block {C : ℕ} (L : CountingLayerLayout C) (p : Fin 13) : Block 2 2 :=
  let R := L.round
  let S := R.survey.scan
  let z := S.walk.edge.zero
  match p.val with
  | 0 => compareBlock z L.fuel
  | 1 => roundReturnBlock R
  | 2 => arithmeticBlock ⟨.copy,R.nextCount,S.expected,false⟩
  | 3 => arithmeticBlock (increaseCommand z S.depth)
  | 4 => arithmeticBlock (decreaseCommand z L.fuel)
  | 5 => arithmeticBlock ⟨.copy,S.walk.vertexCount,R.survey.target,false⟩
  | 6 => arithmeticBlock ⟨.copy,z,R.nextCount,false⟩
  | 7 => arithmeticBlock ⟨.copy,L.sink,R.survey.target,false⟩
  | 8 => arithmeticBlock ⟨.copy,S.walk.vertexCount,S.remaining,false⟩
  | 9 => arithmeticBlock ⟨.copy,z,S.count,false⟩
  | 10 => arithmeticBlock ⟨.copy,z,R.survey.flag,false⟩
  | 11 => surveyReturnBlock L.finalScan
  | _ => compareBlock z R.survey.flag

theorem CountingLayerLayout.block_fits {C : ℕ} (L : CountingLayerLayout C) (p : Fin 13) :
    (L.block p).controls≤L.control := by
  fin_cases p <;> simp [CountingLayerLayout.block,CountingLayerLayout.control,
    compareBlock,arithmeticBlock,surveyReturnBlock,roundReturnBlock] <;> omega

def countingLayerDecision (p : Fin 13) (f : Fin 2) : Option (Fin 13⊕Unit) :=
  match p.val with
  | 0 => some (.inl (if f=0 then 7 else 1))
  | 1 => if f=1 then some (.inl 2) else none
  | 2 => some (.inl 3)
  | 3 => if f=0 then some (.inl 4) else none
  | 4 => if f=0 then some (.inl 5) else none
  | 5 => some (.inl 6)
  | 6 => some (.inl 0)
  | 7 => some (.inl 8)
  | 8 => some (.inl 9)
  | 9 => some (.inl 10)
  | 10 => some (.inl 11)
  | 11 => if f=1 then some (.inl 12) else none
  | _ => if f=0 then some (.inr ()) else none

def countingLayerBranch (p : Fin 13) (f : Fin 2)
    (_ : InputSymbol) (_ : Symbol) (_ : Fin 2) : CommandLoop.Jump 13 :=
  match countingLayerDecision p f with
  | none => .reject
  | some (.inr _) => .accept
  | some (.inl q) => .next q .stay .right

def countingLayerDriver {C : ℕ} (L : CountingLayerLayout C) : Driver 13 L.control 2 2 :=
  blocks L.block L.block_fits 0 countingLayerBranch

def countingLayerAt {C n : ℕ} (L : CountingLayerLayout C) (p : Fin 13)
    (origin : ℕ) (t : ℕ→Symbol) : Config L.control n :=
  blockAt ((countingLayerDriver L).cmd p) origin t

end P13.Diagnostics.Indexed.PhysicalAdapter
