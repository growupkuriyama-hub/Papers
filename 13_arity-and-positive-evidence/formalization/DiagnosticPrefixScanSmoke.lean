import P13.PhysicalScanOracle
import P13.PhysicalCounting.DiagnosticPayloadPrefix

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload value)

private def footer : TableFooter := ⟨2,2,1,[false,true,true,false]⟩
private def cols : Fin CellWorkSize ↪ Fin 22 :=
  ⟨Fin.castLE (by decide : CellWorkSize≤22),fun _ _ h => Fin.ext (congrArg (fun q : Fin 22 => q.val) h)⟩

private def stored (P Q k : ℕ) : ℕ :=
  match k with
  | 5 | 9 => 2
  | 11 | 12 | 13 | 20 => 1
  | 17 => P
  | 18 => Q
  | _ => 0

private def bank (P Q k : ℕ) : Symbol :=
  if k=0 ∨ k=67 then marker
  else if k<67 then payload ((stored P Q ((k-1)%22)).testBit ((k-1)/22))
  else blank

private def scanner := scanOracle cols 16 17 18 19 20 21

private def flatten (c : Config scanner.control (encodeTableFooter footer).length) :
    Config scanner.control (encodeTableFooter footer).length :=
  match c with
  | some (some (p,i,j,t)) =>
    let cells := (List.range 68).toArray.map t
    some (some (p,i,j,fun k => cells[k]?.getD blank))
  | c => c

private def run : ℕ → Config scanner.control (encodeTableFooter footer).length →
    Config scanner.control (encodeTableFooter footer).length
  | 0,c => c
  | fuel+1,c => if atExit scanner.stop c then c else
    let u := TwoTrack.step scanner.code (footerInput footer) c 0
    run fuel (if fuel%64=0 then flatten u else u)

private def observe (P Q : ℕ) (expected : Bool) : Bool :=
  match run 24000 (alignedAt scanner.code.initial 0 1 (bank P Q)) with
  | some (some (p,i,j,t)) =>
    scanner.stop p && i.val==0 && j==1 && t 22==payload expected &&
      t 44==payload false && t 66==payload false && t 0==marker && t 67==marker
  | _ => false

-- The first tested letter is a miss; the next is a hit. The other
-- target is missed by both letters. Check both results with metadata.
#guard observe 0 1 true
#guard observe 1 1 false
#guard !(observe 1 1 true)
