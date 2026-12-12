import P11.TwoTrackGuess

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def tape (W p : ℕ) : Symbol :=
  if p=2 ∨ p=3+4*W then Counter.marker
  else if 3≤p ∧ p<3+4*W then Counter.payload (p%2==0)
  else (false,p%2==1)

private def check (dst : Fin 4) (W want : ℕ) (a : ℕ → Fin 2) : Bool :=
  let M := compile (Guess.program dst)
  let s := encode (Guess.active (Guess.ready dst) (2 : Fin 4) 3 (tape W))
  let step := unboundedStep M (fun _ : Fin 2 => true)
  let w := expand (Guess.script a 0 (2*(4*W)+2))
  let h := 2*(3+4*W)+1
  let (u,ok) := w.foldl (fun (p,good) x =>
    let q := step p x
    (q,good && decide (workHead q≤h))) (s,decide (workHead s≤h))
  let out p :=
    if 3≤p ∧ p<3+4*W ∧ (p-3)%4=dst.val then Counter.payload (want.testBit ((p-3)/4)) else tape W p
  match u with
  | some (some (q,i,j,t)) =>
    ok && decide (q=(phaseCodec 6).symm (.inl ((Guess.codec 4).symm Guess.done))) &&
      i.val==2 && j==4 && (List.range (h+6)).all (fun k => t k==pack out k)
  | _ => false

private def noisy (dst : Fin 4) (v : ℕ) (j : ℕ) : Fin 2 :=
  if j%4=dst.val then Guess.chooseValue dst v j else (if j%3=1 then 1 else 0)

example : check 1 4 10 (noisy 1 10)=true := by native_decide
example : check 3 4 5 (noisy 3 5)=true := by native_decide
example : check 0 4 15 (noisy 0 15)=true := by native_decide
example : check 2 0 0 (noisy 2 3)=true := by native_decide
example : check 1 4 14 (noisy 1 10)=false := by native_decide
