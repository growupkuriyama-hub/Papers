import P13.PhysicalCounting.VirtualMachineInstruction

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def checkStep (d : Bool) (inst : Instruction 2) (I J word : ℕ)
    (status pc I' J' newWord : ℕ) : Bool :=
  let M := simExecute d inst
  let cap := 2+128*4
  let x := fun a : Fin 0 => Fin.elim0 a
  let before := fun j : Fin 128 =>
    if j=initZero then 0 else if j=replayOne then 1 else if j=simStatus d then 0 else
    if j=simPC d then 0 else if j=simInputBound d ∨ j=simWorkBound d then 3 else
    if j=simInput d then I else if j=simHead d then J else if j=simWord d then word else 9
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((before ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec poll (cfg : Config M.control 0) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | fuel+1,some (some (c,i,j,t)) =>
      if j>cap then false else if M.stop c then
        let check := fun (f : Fin 128) (k : ℕ) => (List.range 4).all (fun r =>
          t (2+r*128+f.val)==Counter.payload (k.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        check (simStatus d) status &&
        (status==2 || (check (simPC d) pc && check (simInput d) I' && check (simHead d) J')) &&
        check (simWord d) newWord && check (simInputBound d) 3 &&
        check (simWorkBound d) 3 && check (simStatus (!d)) 9 && check (simWord (!d)) 9 && check 52 9
      else
        let u := if fuel%120=0 then
          let saved := (List.range (cap+2)).toArray.map t
          fun p => saved[p]?.getD blank
          else t
        poll (step M.code x (alignedAt c i j u) 0) fuel
    | _,_ => false
  poll (alignedAt M.code.initial 0 2 tape) 120000

example : checkStep false .accept 1 1 1 1 0 1 1 1 = true := by native_decide
example : checkStep true .reject 1 1 1 2 0 1 1 1 = true := by native_decide
example : checkStep false (.next 1 true .right .left) 1 1 1 0 1 2 0 3 = true := by native_decide
example : checkStep true (.next 1 false .left .right) 1 1 3 0 1 0 2 1 = true := by native_decide
example : checkStep false (.next 1 false .left .right) 0 1 3 2 0 0 1 1 = true := by native_decide
example : checkStep true (.next 1 true .stay .right) 1 2 0 2 0 1 2 4 = true := by native_decide
example : checkStep true (.next 1 true .stay .right) 1 2 0 0 1 1 2 4 = false := by native_decide

#check @sim_execute_first
