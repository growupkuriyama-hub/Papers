import P13.PhysicalSourceRead
import P13.EffectiveLabelImage
import P13.ForestHeightBridge

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Counter
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping
open P13.RegularTupleLabels

namespace Paper13SourceReadRegression

private def input (i : Fin 2) : Bool := i=0
private def tape (v : Bool) (j : ℕ) : Symbol :=
  if j=0 ∨ j=3 then marker else if j=1 then payload true else if j=2 then payload v else blank

private def expected (sym : InputSymbol) : Fin (controlSize (2+(5+4))) :=
  (phaseCodec _).symm (aligned (@rightPC 2 (5+4) (@rightPC 5 4 (symbolPC sym))))

private def result (v : Bool) : Bool :=
  let initial := encode (mapConfig leftPC (rewindConfig 0 (2 : Fin 4) 1 (tape v)))
  match read (unboundedStep (compile absoluteSeek) input) initial
    (List.replicate 128 (0 : Fin 1)) with
  | some (some (pc,i,j,u)) =>
    if v then (pc==expected .rightEnd) && (i==3) && (j==0) && (u 7)
    else (pc==expected (.bit true)) && (i==1) && (j==0) && (u 7)
  | _ => false

#guard result false
#guard result true
#guard (advance (0 : Fin 4) 3 (3 : Fin 4)).val == 0
#guard (advance (3 : Fin 4) 3 (0 : Fin 4)).val == 3

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

private def allFalse : PosWord Bool→ₙ* Bool := ⟨fun _ => false,fun _ _ => rfl⟩
#guard (positiveImage allFalse).card == 1
#guard false ∈ positiveImage allFalse
#guard true ∉ positiveImage allFalse

#check @compiled_arc_observation
#check @sequentialTable_exact
#check @effectiveDfaRun_exact
#check @effectiveDfaRun_steps
#check @P13.OneHole.ForestCut.safe_width_from_RamseyanHeight

end Paper13SourceReadRegression
