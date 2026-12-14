import P13.PhysicalTableAddress
import P13.TransitionEdgeReads

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Counter
open P13.Diagnostics.Indexed.TransitionTape

namespace Paper13TransitionTapeRegression

private def table (p a : Fin 2) : Fin 2 :=
  if p=a then 1 else 0

private def putValue (p a : Fin 2) (slot : ℕ) : ℕ :=
  match slot with
  | 1 => a.val
  | 2 => 1
  | 3 => 1
  | 4 => p.val
  | 5 => 2
  | 7 => 3
  | _ => 0

private def scratch (p a : Fin 2) (j : ℕ) : Symbol :=
  if j=0 ∨ j=25 then marker
  else if j<25 then payload ((putValue p a ((j-1)%8)).testBit ((j-1)/8))
  else blank

private def seen {q n : ℕ} : UnboundedState q n → Option (Fin q × Fin (n+2) × ℕ)
  | some (some (pc,i,j,_)) => some (pc,i,j)
  | _ => none

private def observe (p a : Fin 2) : Bool :=
  let t := scratch p a
  let reader := compile rawQuery
  let pr := raw (w:=1) (by decide) table
  let start := encode (rawQueryStart (5 : Fin 6) 0 t)
  let goal := inputIndex (address p a (0 : Fin 1))
  let stop := encode (rawQueryReturn (.bit ((table p a).val.testBit 0)) goal 0 t)
  seen (read (unboundedStep reader pr) start (List.replicate 6000 (0 : Fin 1))) == seen stop

#guard observe 1 1
#guard observe 1 0
#guard (decodedTable (raw (w:=1) (by decide) table) (5 : Fin 6) 1 1).val == 1
#guard (decodedTable (raw (w:=1) (by decide) table) (5 : Fin 6) 1 0).val == 0

#check @P13.Diagnostics.Indexed.PhysicalAdapter.absolute_binary_bounded
#check @P13.Diagnostics.Indexed.PhysicalAdapter.sourceArc_bounded_observation
#check @P13.Diagnostics.Indexed.PhysicalAdapter.tableBit_bounded_observation
#check @compiled_transition_bit
#check @ordinalEdge_readBits

end Paper13TransitionTapeRegression
