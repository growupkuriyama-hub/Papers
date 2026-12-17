import P11.TwoTrackStrideBank

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def m : Source 4 2 where
  initial := 0
  action p _ b a :=
    if p=0 then .next 1 (Counter.payload (a==1)) .stay .right
    else if p=1 then .next 2 (Counter.payload (a==1)) .stay .left
    else if p=2 then .next 3 b .stay .stay
    else .reject

private def aux (j : ℕ) : Symbol := Counter.payload (j%2==0)

private def test (as : List (Fin 2)) (want₁ want₂ : Bool) : Bool :=
  let M := compile (PreservedStride.program m)
  let start := encode (PreservedStride.encode aux
    (some (some ((0 : Fin 4),(0 : Fin 2),1,fun _ => blank))))
  let step := unboundedStep M (fun j : Fin 0 => j.elim0)
  let (p,ok) := (expand as).foldl (fun (p,ok) a =>
    let u := step p a
    (u,ok && decide (workHead u≤11))) (start,true)
  match p with
  | some (some (state,_,j,t)) =>
      ok && j==4 &&
        decide (state=(phaseCodec (RowStride.size 4)).symm
          (.inl ((RowStride.codec 4).symm (RowStride.entry (3 : Fin 4))))) &&
        t 5==want₁ && t 9==want₂ &&
        (List.range 5).all (fun h => t (4*h+2)==(aux h).1 && t (4*h+3)==(aux h).2)
  | _ => false

example : test [1,0,0,1,0,1] true false=true := by native_decide
example : test [1,1,0,0,0,0] true false=true := by native_decide
example : test [1,0,0,1,0,1] false true=false := by native_decide
example : test [1,0,0,1,0] true false=false := by native_decide
