import P11.TwoTrackVertexReturn
import P11.TwoTrackCommandLoop

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open CommandLoop

private def table (n p : ℕ) : Symbol :=
  if p=1 ∨ p=10 then Counter.marker
  else if 2≤p ∧ p<10 then
    let v := if (p-2)%4=0 then n else 3
    Counter.payload (v.testBit ((p-2)/4))
  else blank

private def D : Driver 2 (Guess.selectSize 4) 2 2 where
  cmd p := Guess.selectProgram (0 : Fin 4) (if p=0 then 1 else 3) 2
  entry := 0
  returned _ s := if Guess.selectExit (C:=4) s then some (if Guess.selectFlag (C:=4) s then 1 else 0) else none
  branch p f _ _ _ :=
    if f=0 then .reject else if p=0 then .next 1 .stay .stay else .accept

private def check (n : ℕ) (a : Fin 2) : Bool :=
  let m := compile (program D)
  let s := encode (mapConfig (pc (0 : Fin 2)) (Guess.selectStart (1 : Fin 4) (0 : Fin 2) 1 (table n)))
  let step := unboundedStep m (fun u : Fin 0 => u.elim0)
  let (p,ok) := (List.range 900).foldl (fun (p,good) tick =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 24).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,good && decide (workHead u≤21))) (s,true)
  p.isNone && ok

example : check 1 0=true := by native_decide
example : check 3 0=true := by native_decide
example : check 0 0=false := by native_decide
example : check 3 1=false := by native_decide
