import P13.PhysicalCounting.VirtualInputFeeder

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def tinyWriter : BinaryWriter 1 1 :=
  ⟨⟨0,fun _ _ _ _ => .accept⟩,fun _ _ _ _ => some true⟩

private def feederTest (head expected : ℕ) : Bool :=
  let A := feedVirtual tinyWriter
  let cap := 2+128*3
  let x := fun a : Fin 0 => Fin.elim0 a
  let regs := fun j : Fin 128 =>
    if j=initZero then 0 else if j=replayOne then 1 else if j=simInput true then head else
    if j=simInputBound false then 2 else if j=simWorkBound false then 1 else 7
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((regs ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec poll (cfg : Config A.control 0) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | fuel+1,some (some (pc,i,j,t)) =>
      if j>cap then false else if A.stop pc then
        let cv := fun (col : Fin 128) (k : ℕ) => (List.range 3).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (k.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        cv observedVirtualSymbol expected && cv replayCursor.count 1 &&
        cv (simInput true) head && cv (simWord true) 7 && cv (simInputBound false) 2
      else
        let u := if fuel%160=0 then
          let a := (List.range (cap+2)).toArray.map t
          fun p => a[p]?.getD blank
          else t
        poll (step A.code x (alignedAt pc i j u) 0) fuel
    | _,_ => false
  poll (alignedAt A.code.initial 0 2 tape) 60000

example : feederTest 0 (Counter.symbolPC .leftEnd).val = true := by native_decide
example : feederTest 1 (Counter.symbolPC (.bit true)).val = true := by native_decide
example : feederTest 2 (Counter.symbolPC .rightEnd).val = true := by native_decide
example : feederTest 2 (Counter.symbolPC (.bit true)).val = false := by native_decide

#check @feed_virtual_first
