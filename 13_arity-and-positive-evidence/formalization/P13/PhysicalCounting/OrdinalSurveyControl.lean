import P13.PhysicalCounting.SurveyArithmetic
import P13.PhysicalCounting.SurveyWalkBlock

/-! Fixed physical sites for the count-only ordinal survey.
The caller columns are separate from the mutable work of the
nested walk. The later flagged survey will need an additional query. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop

structure OrdinalSurveyLayout (C : ℕ) where
  walk : OracleWalkLayout C
  source : Fin C
  depth : Fin C
  remaining : Fin C
  count : Fin C
  expected : Fin C

def OrdinalSurveyLayout.caller {C : ℕ} (L : OrdinalSurveyLayout C) : List (Fin C) :=
  [L.source,L.depth,L.remaining,L.count,L.expected]

def OrdinalSurveyLayout.control {C : ℕ} (L : OrdinalSurveyLayout C) : ℕ :=
  4*L.walk.control+1+Wide.size C

def OrdinalSurveyLayout.block {C : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8) : Block 2 2 :=
  match p.val with
  | 0 => compareBlock L.walk.edge.zero L.remaining
  | 1 => arithmeticBlock (decreaseCommand L.walk.edge.zero L.remaining)
  | 2 => arithmeticBlock ⟨.copy,L.source,L.walk.current,false⟩
  | 3 => arithmeticBlock ⟨.copy,L.remaining,L.walk.goal,false⟩
  | 4 => arithmeticBlock ⟨.copy,L.depth,L.walk.fuel,false⟩
  | 5 => surveyWalkBlock L.walk
  | 6 => arithmeticBlock (increaseCommand L.walk.edge.zero L.count)
  | _ => compareBlock L.expected L.count

theorem OrdinalSurveyLayout.block_fits {C : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8) :
    (L.block p).controls≤L.control := by
  fin_cases p <;>
    simp [OrdinalSurveyLayout.block,OrdinalSurveyLayout.control,compareBlock,arithmeticBlock,surveyWalkBlock]

def ordinalSurveyDecision (p : Fin 8) (f a : Fin 2) : Option (Fin 8⊕Unit) :=
  match p.val with
  | 0 => some (.inl (if f=0 then 7 else 1))
  | 1 => if f=0 then some (.inl (if a=0 then 0 else 2)) else none
  | 2 => some (.inl 3)
  | 3 => some (.inl 4)
  | 4 => some (.inl 5)
  | 5 => if f=1 then some (.inl 6) else none
  | 6 => if f=0 then some (.inl 0) else none
  | _ => if f=0 then some (.inr ()) else none

def ordinalSurveyBranch (p : Fin 8) (f : Fin 2) (_ : InputSymbol) (_ : Symbol) (a : Fin 2) :
    CommandLoop.Jump 8 :=
  match ordinalSurveyDecision p f a with
  | some (.inl q) => .next q .stay .right
  | some (.inr _) => .accept
  | none => .reject

def ordinalSurveyDriver {C : ℕ} (L : OrdinalSurveyLayout C) : Driver 8 L.control 2 2 :=
  blocks L.block L.block_fits 0 ordinalSurveyBranch

def ordinalSurveyAt {C n : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8) (b : ℕ) (t : ℕ→Symbol) :
    Config L.control n := blockAt ((ordinalSurveyDriver L).cmd p) b t

end P13.Diagnostics.Indexed.PhysicalAdapter
