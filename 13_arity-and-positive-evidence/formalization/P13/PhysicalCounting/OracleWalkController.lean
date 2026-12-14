import P13.PhysicalCounting.OracleCountdownTick
import P13.PhysicalCounting.BoundedCommandBlocks

/-! Fixed four-site physical countdown controller. The comparison,
bounded guess, seeded virtual-edge step and final comparison are
separate callable blocks. All vertex data stay in bank columns. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop (Block Jump blocks arithmeticBlock selectBlock)

structure OracleWalkLayout (C : ℕ) where
  edge : RunningEdgeLayout C
  seedOld : SeedSources C
  seedNew : SeedSources C
  vertexCount : Fin C
  current : Fin C
  guess : Fin C
  rangeScratch : Fin C
  fuel : Fin C
  goal : Fin C

def OracleWalkLayout.tick {C : ℕ} (L : OracleWalkLayout C) :=
  countdownTick L.edge L.seedOld L.seedNew L.current L.guess L.fuel

def OracleWalkLayout.fuelCompare {C : ℕ} (L : OracleWalkLayout C) : Wide.Command C :=
  ⟨.compare,L.edge.zero,L.fuel,false⟩

def OracleWalkLayout.goalCompare {C : ℕ} (L : OracleWalkLayout C) : Wide.Command C :=
  ⟨.compare,L.current,L.goal,false⟩

def OracleWalkLayout.tickBlock {C : ℕ} (L : OracleWalkLayout C) : Block 2 2 where
  controls := L.tick.control
  source := singleChoice L.tick.code 2
  returned k := if L.tick.stop k then some 0 else none

def OracleWalkLayout.block {C : ℕ} (L : OracleWalkLayout C) (p : Fin 4) : Block 2 2 :=
  if p=0 then arithmeticBlock L.fuelCompare
  else if p=1 then selectBlock L.vertexCount L.guess L.rangeScratch
  else if p=2 then L.tickBlock
  else arithmeticBlock L.goalCompare

def OracleWalkLayout.control {C : ℕ} (L : OracleWalkLayout C) : ℕ :=
  Wide.size C+Guess.selectSize C+L.tick.control

theorem OracleWalkLayout.block_fits {C : ℕ} (L : OracleWalkLayout C) (p : Fin 4) :
    (L.block p).controls≤L.control := by
  unfold OracleWalkLayout.block OracleWalkLayout.control
  split
  · change Wide.size C≤_
    omega
  · split
    · change Guess.selectSize C≤_
      omega
    · split
      · change L.tick.control≤_
        omega
      · change Wide.size C≤_
        omega

def oracleWalkBranch (p : Fin 4) (flag : Fin 2) (_ : InputSymbol) (_ : Symbol) (_ : Fin 2) : CommandLoop.Jump 4 :=
  if p=0 then .next (if flag=0 then 3 else 1) .stay .right
  else if p=1 then if flag=1 then .next 2 .stay .stay else .reject
  else if p=2 then .next 0 .stay .stay
  else if flag=0 then .accept else .reject

def oracleWalkDriver {C : ℕ} (L : OracleWalkLayout C) : CommandLoop.Driver 4 L.control 2 2 :=
  blocks L.block L.block_fits 0 oracleWalkBranch

theorem oracle_walk_zero_flag (i : InputSymbol) (s : Symbol) (a : Fin 2) :
    oracleWalkBranch 0 0 i s a=.next 3 .stay .right := rfl

theorem oracle_walk_bad_guess (i : InputSymbol) (s : Symbol) (a : Fin 2) :
    oracleWalkBranch 1 0 i s a=.reject := rfl

theorem oracle_walk_legal_guess (i : InputSymbol) (s : Symbol) (a : Fin 2) :
    oracleWalkBranch 1 1 i s a=.next 2 .stay .stay := rfl

theorem oracle_walk_tick_returns (i : InputSymbol) (s : Symbol) (a f : Fin 2) :
    oracleWalkBranch 2 f i s a=.next 0 .stay .stay := rfl

theorem oracle_walk_finish (i : InputSymbol) (s : Symbol) (a : Fin 2) :
    oracleWalkBranch 3 0 i s a=.accept ∧ oracleWalkBranch 3 1 i s a=.reject := ⟨rfl,rfl⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
