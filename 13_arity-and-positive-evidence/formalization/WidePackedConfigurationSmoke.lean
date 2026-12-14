import P13.PhysicalCounting.WidePackedConfiguration

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def L : Fin 10↪Fin 14 := ⟨![3,4,5,6,7,8,9,10,11,12],by decide⟩
private def cap : ℕ := 2+14*9

private def packedCheck (ordinal ctrl inp work word : ℕ) : Bool :=
  let r := widePackedActive L
  let x := fun i : Fin 2 => i==1
  let v := fun (a : ℕ) =>
    if a=3 then 1 else if a=4 then 2 else if a=5 then ordinal else
    if a=6 then 8 else if a=7 then 3 else if a=8 then 4 else
    if 9≤a && a≤11 then 0 else 15
  let tape := fun a =>
    if a=1 ∨ a=cap then Counter.marker else if 2≤a ∧ a<cap then
      Counter.payload ((v ((a-2)%14)).testBit ((a-2)/14)) else blank
  let rec loop (s : Config r.control 2) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if r.stop p then
        let ok := fun col value => (List.range 9).all (fun bit => t (2+14*bit+col)==Counter.payload (value.testBit bit))
        i.val==2 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        ok 0 15 && ok 13 15 && ok 5 word && ok 9 work && ok 10 inp && ok 11 ctrl
      else
        let u := if fuel%64=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun i => data[i]?.getD blank
          else t
        loop (step r.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt r.code.initial 2 2 tape) 180000

example : packedCheck 287 2 3 2 5=true := by native_decide
example : packedCheck 2 0 0 0 0=true := by native_decide
example : packedCheck 287 2 2 2 5=false := by native_decide

#check @wide_packed_active_first
