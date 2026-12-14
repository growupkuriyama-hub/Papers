import P13.PhysicalCounting.WidePackConfiguration

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def L : Fin 8↪Fin 11 := ⟨![2,3,4,5,6,7,8,9],by decide⟩
private def cap : ℕ := 2+11*9

private def checkPack (state inputPos workPos word expected : ℕ) : Bool :=
  let A := widePackConfiguration L
  let x := fun i : Fin 2 => i.val==1
  let before := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      let col := (p-2)%11
      let v := if col=2 then 0 else if col=3 then state else if col=4 then 4 else
        if col=5 then inputPos else if col=6 then 3 else if col=7 then workPos else
        if col=8 then 8 else if col=9 then word+2 else 11
      Counter.payload (v.testBit ((p-2)/11))
    else blank
  let rec loop (s : Config A.control 2) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        let ok := fun c v => (List.range 9).all (fun r => t (2+11*r+c)==Counter.payload (v.testBit r))
        i.val==2 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
          ok 0 11 && ok 10 11 && ok 9 expected
      else
        let u := if fuel%96=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 2 2 before) 90000

example : checkPack 2 3 2 5 287=true := by native_decide
example : checkPack 0 0 0 0 2=true := by native_decide
example : checkPack 2 3 2 5 286=false := by native_decide

#check @wide_pack_configuration_first
