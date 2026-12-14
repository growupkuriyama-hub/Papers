import P13.PhysicalCounting.DiagnosticPayloadPrefix

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def footer : TableFooter := ⟨2,1,1,[false,true]⟩
private def slotMap : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide : 4≤6),fun _ _ h => Fin.ext (congrArg (fun q : Fin 6 => q.val) h)⟩
private def smallBank (p : ℕ) : Symbol :=
  if p=0 ∨ p=13 then marker
  else if p=2 ∨ p=3 ∨ p=11 then payload true
  else if 0<p ∧ p<13 then payload false else blank

private def runCell : ℕ → Config (CellLookupSize 6) (encodeTableFooter footer).length →
    Config (CellLookupSize 6) (encodeTableFooter footer).length
  | 0,c => c
  | k+1,c => if atExit (cellLookupExit (C:=6)) c then c else
    runCell k (TwoTrack.step (cellLookup slotMap (0 : Fin 6) 4 5) (footerInput footer) c 0)

-- Look up the final one-bit transition, starting at the real right
-- marker. The result is 1 and the head stops on the first footer
-- delimiter. There is no right-end symbol at that position.
private def finalCell : Bool :=
  let init := mapConfig leftPC (lookupStart (4 : Fin 6) (Fin.last _) 1 smallBank)
  match runCell 600 init with
  | some (some (pc,i,j,t)) =>
    cellLookupExit (C:=6) pc && i.val==3 && j==1 && t 4==payload true &&
      t 10==payload false && t 11==payload true && decide (readInput (footerInput footer) i=.bit false)
  | _ => false

#guard finalCell
