import P13.PhysicalCounting.VirtualCursorRead

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def cols : CursorColumns := ⟨48,49,50,45,by decide,by decide⟩

private def symbolTest (head count : ℕ) (bit : Bool) (wanted : InputSymbol) : Bool :=
  let A := cursorSymbolCode cols 68 51
  let width := 3
  let cap := 2+128*width
  let x := fun i : Fin 0 => Fin.elim0 i
  let regs := fun (j : Fin 128) =>
    if j=initZero then 0 else if j=cols.one then 1
    else if j=68 then head else if j=cols.target then head-1
    else if j=cols.count then count else if j=cols.latch then bit.toNat else 5
  let put := fun (j : Fin 128) => if j=51 then (Counter.symbolPC wanted).val else regs j
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((regs ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec poll (cfg : Config A.control 0) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | fuel+1,some (some (pc,i,j,t)) =>
      if j>cap then false else if A.stop pc then
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        (List.range (128*width)).all (fun p =>
          t (p+2)==Counter.payload ((put ⟨p%128,by omega⟩).testBit (p/128)))
      else
        let u := if fuel%120=0 then
          let saved := (List.range (cap+2)).toArray.map t
          fun p => saved[p]?.getD blank
          else t
        poll (step A.code x (alignedAt pc i j u) 0) fuel
    | _,_ => false
  poll (alignedAt A.code.initial 0 2 tape) 18000

example : symbolTest 0 0 false .leftEnd = true := by native_decide
example : symbolTest 1 0 false .rightEnd = true := by native_decide
example : symbolTest 1 1 false (.bit false) = true := by native_decide
example : symbolTest 2 2 true (.bit true) = true := by native_decide
example : symbolTest 3 2 true .rightEnd = true := by native_decide
example : symbolTest 3 2 true (.bit true) = false := by native_decide

#check @cursor_symbol_code_correct
