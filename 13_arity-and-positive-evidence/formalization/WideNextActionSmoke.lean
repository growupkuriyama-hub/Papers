import P13.PhysicalCounting.WideNextAction

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def wordCols : Fin 8↪Fin 17 := ⟨![0,1,2,3,4,5,6,7],by decide⟩
private def headCols : Fin 6↪Fin 17 := ⟨![8,9,10,11,12,13],by decide⟩
private def cap : ℕ := 2+17*4

private def checkNext (I J : ℕ) (set good : Bool) (newI newJ newWord : ℕ) : Bool :=
  let A := wideNextAction wordCols headCols set .right .left
  let x := fun _ : Fin 1 => false
  let before := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      let col := (p-2)%17
      let v := if col=1 ∨ col=11 then J else if col=2 ∨ col=6 ∨ col=8 then 1 else
        if col=3 ∨ col=7 then 10 else if col=9 then I else if col=10 then 3 else
        if col=12 then 4 else if col≥14 then 7 else 0
      Counter.payload (v.testBit ((p-2)/17))
    else blank
  let rec loop (s : Config (WideNextActionSize wordCols) 1) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if wideNextActionExit wordCols p then
        let ok := fun col v => (List.range 4).all (fun r => t (2+17*r+col)==Counter.payload (v.testBit r))
        i.val==1 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        wideNextActionGood wordCols p==good && ok 7 newWord && ok 14 7 && ok 16 7 &&
          (!good || (ok 9 newI && ok 11 newJ))
      else loop (step A x s 0) fuel
    | _,_ => false
  loop (alignedAt A.initial 1 2 before) 12000

example : checkNext 1 1 false true 2 0 8=true := by native_decide
example : checkNext 2 1 false false 0 0 8=true := by native_decide
example : checkNext 1 0 true false 0 0 11=true := by native_decide
example : checkNext 1 0 true true 2 0 11=false := by native_decide

#check @wide_next_action_first
#check @wide_next_action_good
