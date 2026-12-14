import P13.PhysicalCounting.DiagnosticBitLength

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def L : BitLengthColumns 5 :=
  ⟨0,1,2,3,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

private def exampleTape (a p : ℕ) : Symbol :=
  if p=0 ∨ p=26 then marker
  else if p≤25 then
    payload (if (p-1)%5=1 then a.testBit ((p-1)/5) else (p-1)%5≠0)
  else blank

private def execute (fuel : ℕ) (q : Config (8*Wide.size 5) 0) : Config (8*Wide.size 5) 0 :=
  match fuel with
  | 0 => q
  | j+1 => if atExit (nodeExit bitLengthStop) q then q else
      execute j (TwoTrack.step (drive (bitLengthDriver L)) (fun i => Fin.elim0 i) q 0)

private def physicalWidth (a : ℕ) : Option ℕ :=
  match execute 2400 (driveStart (bitLengthDriver L) 0 0 1 (exampleTape a)) with
  | some (some (pc,i,j,u)) =>
    if nodeExit bitLengthStop pc && i.val=0 && j=1 && u 0=marker && u 26=marker &&
      (List.range 5).all (fun r => u (5*r+2)=payload (a.testBit r))
    then some (TwoTrack.Counter.value ((List.range 5).map (fun r => u (5*r+3)=payload true)))
    else none
  | _ => none

#guard physicalWidth 0 == some 0
#guard physicalWidth 1 == some 1
#guard physicalWidth 2 == some 2
#guard physicalWidth 7 == some 3
#guard physicalWidth 8 == some 4
#guard physicalWidth 8 != some 3
