import P13.PhysicalCounting.VirtualCursorCell

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def cols : CursorColumns := ⟨41,42,43,45,by decide,by decide⟩

private def checkCursor (event : Option Bool) (target count latch count' latch' : ℕ) : Bool :=
  let A := cursorAction cols event
  let x := fun i : Fin 0 => Fin.elim0 i
  let width := 3
  let cap := 2+128*width
  let regs := fun (j : Fin 128) =>
    if j=initZero then 0 else if j=cols.one then 1 else if j=cols.target then target else
    if j=cols.count then count else if j=cols.latch then latch else 5
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((regs ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec poll (cfg : Config A.control 0) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | fuel+1,some (some (pc,i,j,t)) =>
      if j>cap then false else if A.stop pc then
        let isValue := fun (col : Fin 128) (v : ℕ) => (List.range width).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        isValue cols.target target && isValue cols.count count' && isValue cols.latch latch' &&
        isValue 70 5
      else
        let u := if fuel%100=0 then
          let saved := (List.range (cap+2)).toArray.map t
          fun p => saved[p]?.getD blank
          else t
        poll (step A.code x (alignedAt pc i j u) 0) fuel
    | _,_ => false
  poll (alignedAt A.code.initial 0 2 tape) 10000

example : checkCursor none 2 2 1 2 1 = true := by native_decide
example : checkCursor (some true) 2 2 0 3 1 = true := by native_decide
example : checkCursor (some false) 2 2 1 3 0 = true := by native_decide
example : checkCursor (some true) 1 2 0 3 0 = true := by native_decide
example : checkCursor (some true) 1 2 0 3 1 = false := by native_decide

#check @cursor_action_first
