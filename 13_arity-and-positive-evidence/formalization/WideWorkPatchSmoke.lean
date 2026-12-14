import P13.PhysicalCounting.WideWorkPatch

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def sel : Fin 8↪Fin 10 := ⟨![1,2,3,4,5,6,7,8],by decide⟩
private def cap : ℕ := 2+10*4

private def checkPatch (j : ℕ) (want : Bool) (result : ℕ) : Bool :=
  let A := wideWorkPatch sel want
  let x := fun _ : Fin 1 => false
  let before := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      let k := (p-2)%10
      let v := if k=0 ∨ k=9 then 9 else if k=2 then j else
        if k=3 ∨ k=7 then 1 else if k=4 ∨ k=8 then 10 else 0
      Counter.payload (v.testBit ((p-2)/10))
    else blank
  let rec loop (s : Config A.control 1) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        let ok := fun col v => (List.range 4).all (fun r => t (2+10*r+col)==Counter.payload (v.testBit r))
        i.val==1 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
          ok 0 9 && ok 9 9 && ok 8 result
      else loop (step A.code x s 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 1 2 before) 10000

example : checkPatch 1 false 8=true := by native_decide
example : checkPatch 0 true 11=true := by native_decide
example : checkPatch 3 true 10=true := by native_decide
example : checkPatch 1 false 10=false := by native_decide

#check @wide_work_patch_first
