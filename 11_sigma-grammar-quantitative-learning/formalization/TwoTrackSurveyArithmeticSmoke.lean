import P11.TwoTrackSurveyPredicate

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape

private def lane (x y f : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=2 then x else if j=4 then f else if j=5 then y else 7)
      else if j=1 then 0 else if j=2 then 12 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (cmd : Wide.Command slots) (x y f : ℕ) (want : Bool) (f' : ℕ) : Bool :=
  let M := compile (cmd.macro (c:=2))
  let t := PreservedStride.weave (lane x y f false) (lane x y f true)
  let start := encode (censusArithStart cmd (0 : Fin 2) 1 t)
  let step := unboundedStep M (Fin.elim0 (α:=Bool))
  let finish p :=
    match p with
    | some (some (q,_,_,_)) =>
      match phaseCodec (Wide.size slots) q with
      | .inl c => Wide.exit c
      | _ => false
    | _ => false
  let p := (List.range 1800).foldl
    (fun p _ => if finish p then p else step p 1) start
  let e := PreservedStride.weave (lane x y f' false) (lane x y f' true)
  match p with
  | some (some (q,i,j,t)) =>
    (match phaseCodec (Wide.size slots) q with
      | .inl c => c == (Wide.codec slots).symm (Wide.done want)
      | _ => false) && i==0 && j==6 &&
      (List.range 140).all (fun k => t k==pack e k)
  | _ => false

example : check compareQuery 9 9 2 false 2=true := by native_decide
example : check compareQuery 9 1 2 true 2=true := by native_decide
example : check setFound 9 1 0 true 15=true := by native_decide
example : check setFound 9 1 15 true 15=true := by native_decide

example : Query.edge.block.returned (Query.edge.resultPC false)=some 0 := by decide
example : Query.edge.block.returned (Query.edge.resultPC true)=some 1 := by decide
example : Query.target.block.returned (Query.target.resultPC false)=some 0 := by decide
example : Query.target.block.returned (Query.target.resultPC true)=some 1 := by decide
