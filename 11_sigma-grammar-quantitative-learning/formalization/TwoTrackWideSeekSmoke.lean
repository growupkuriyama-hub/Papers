import P11.TwoTrackWideAbsolute

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def input (i : Fin 4) : Bool := i.val=1 || i.val=3

private def contents (v j : ℕ) : Symbol :=
  if j=2 ∨ j=15 then Counter.marker
  else if 2<j ∧ j<15 then
    let col := (j-3)%4
    let row := (j-3)/4
    let v' := if col=0 then 5 else if col=2 then v else if col=3 then 2 else 0
    Counter.payload (v'.testBit row)
  else if j%2=0 then Counter.payload true else blank

private def zero : Fin 4 := 1
private def addr : Fin 4 := 2

private def frame (v : ℕ) (u : ℕ → Bool) : Bool :=
  (List.range 38).all fun p =>
    -- Only the three payload cells in column two are consumed.
    if p/2=5 ∨ p/2=9 ∨ p/2=13 then true else u p==pack (contents v) p

private def check (absolute : Bool) (v : ℕ) (i : Fin 6) (out : Option (InputSymbol × ℕ)) : Bool :=
  let C := 4
  let fuel := 4*(i.val+2+(v+1)*(4*12+3))
  let steps := List.replicate fuel (0 : Fin 1)
  if absolute then
    let m := compile (Wide.absolute zero addr)
    let p₀ := encode (Wide.absoluteStart (C:=C) i 3 (contents v))
    let (p,ok) := steps.foldl (fun (p,ok) a => let u := unboundedStep m input p a
      (u,ok && decide (workHead u≤31))) (p₀,true)
    ok && match p,out with
    | some none,none => true
    | some (some (s,i,j,t)),some (x,n) =>
      let q : Fin (2+(Wide.size 4+4)) := rightPC (rightPC (Counter.symbolPC x))
      (s==(phaseCodec _).symm (aligned q)) && (i.val==n) && (j==4) && frame v t
    | _,_ => false
  else
    let m := compile (Wide.seek zero addr)
    let p₀ := encode (Wide.seekStart zero i 3 (contents v))
    let p := read (unboundedStep m input) p₀ steps
    match p,out with
    | some none,none => true
    | some (some (s,i,j,t)),some (x,n) =>
      let q : Fin (Wide.size 4+4) := rightPC (Counter.symbolPC x)
      (s==(phaseCodec _).symm (aligned q)) && (i.val==n) && (j==4) && frame v t
    | _,_ => false

example : check false 0 0 (some (.leftEnd,0)) = true := by native_decide
example : check false 1 0 (some (.bit false,1)) = true := by native_decide
example : check false 1 1 (some (.bit true,2)) = true := by native_decide
example : check false 3 2 (some (.rightEnd,5)) = true := by native_decide
example : check false 4 2 none = true := by native_decide
example : check true 2 5 (some (.bit true,2)) = true := by native_decide
example : check true 0 4 (some (.leftEnd,0)) = true := by native_decide
example : check true 5 2 (some (.rightEnd,5)) = true := by native_decide
example : check true 6 2 none = true := by native_decide
