import P13.PhysicalCounting.DiagnosticBlankWorkspace
import P13.PhysicalCounting.DiagnosticTableFooter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack
open TwoTrack.Counter (marker payload)

private def seed (p : ℕ) : Symbol :=
  match p with
  | 0 | 7 => marker
  | 1 | 2 => payload true
  | 3 | 5 | 6 => payload false
  | _ => blank

private def cleanCheck : Bool :=
  let M := tidyBank (2 : Fin 3) (1 : Fin 3)
  match read (TwoTrack.step M (fun (_ : Fin 1) => false)) (bankAt M.initial 1 4 seed)
      (List.replicate 80 0) with
  | some (some (p,i,j,t)) =>
    tidyExit 3 p && (i.val==1) && (j==0) && (t 0==marker) && (t 1==payload true) &&
    (List.range 5).all (fun k => t (k+2)==payload false) && (t 7==marker)
  | _ => false

#guard cleanCheck

private def valid : TableFooter := ⟨2,1,1,[true,false]⟩
private def wrongLength : TableFooter := ⟨2,1,1,[true]⟩
#guard encodeTableFooter valid == [true,false,false,true,true,false,true,false,true]
#guard decodeTableFooter (encodeTableFooter valid) == some valid
#guard decodeTableFooter (encodeTableFooter wrongLength) == none
#guard decodeTableFooter [true,true,true] == none
