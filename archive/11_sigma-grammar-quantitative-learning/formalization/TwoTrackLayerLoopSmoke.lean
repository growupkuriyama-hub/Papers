import P11.TwoTrackLayerLoop

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v := if odd then
      (if j=0 ∨ j=7 then 1 else if j=5 ∨ j=6 then 9 else if j=2 ∨ j=3 ∨ j=4 then 7 else 0)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def censusChoices (p : Fin 4) (q : Fin Round.size) : Bool :=
  if h : q.val<roundCheckSize then
    match (finSumFinEquiv (m:=4*Wide.size slots) (n:=4*ctl .edge+1)).symm ⟨q.val,h⟩ with
    | .inr z =>
      match (finSumFinEquiv (m:=4*ctl .edge) (n:=1)).symm z with
      | .inl z' =>
        let r := (finProdFinEquiv (m:=4) (n:=ctl .edge)).symm z'
        r.1==0 && (Flagged.driver .edge (p==2)).returned r.1 r.2==some 0
      | _ => false
    | _ => false
  else false

private def classifyLayer (u : Fin layerStepSize) : Bool × Bool :=
  match (finSumFinEquiv (m:=withRoundSize) (n:=commitOddSize)).symm u with
  | .inr _ => (false,false)
  | .inl q =>
    match (finSumFinEquiv (m:=layerBankSize) (n:=4*Round.size+1)).symm q with
    | .inl _ => (false,false)
    | .inr q' =>
      match (finSumFinEquiv (m:=4*Round.size) (n:=1)).symm q' with
      | .inl v =>
        let w := (finProdFinEquiv (m:=4) (n:=Round.size)).symm v
        if w.1=0 then (Round.controller.returned w.1 w.2==some 0,false)
        else (false,(w.1==1 || w.1==2) && censusChoices w.1 w.2)
      | _ => (false,false)

private def classify (s : UnboundedState (controlSize (2*LayerLoop.size+1))
    (Wide.graphSize (1 : Fin 2) 0)) : Bool × Bool :=
  match s with
  | some (some (p,_,_,_)) =>
    match phaseCodec _ p with
    | .inr (.inl (u,_)) =>
      match (finSumFinEquiv (m:=2*LayerLoop.size) (n:=1)).symm u with
      | .inr _ => (false,false)
      | .inl r =>
        let w := (finProdFinEquiv (m:=2) (n:=LayerLoop.size)).symm r
        if h : w.1=1 ∧ w.2.val<layerStepSize then classifyLayer ⟨w.2.val,h.2⟩
        else (false,false)
    | _ => (false,false)
  | _ => (false,false)

private def test (edge guessed : Bool) (total : ℕ) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun x y => edge && x==1 && y==0
  let M := compile LayerLoop.returning
  let inp := Wide.graphInput (Wide.graphArc A) (1 : Fin 2) 0
  let step := unboundedStep M inp
  let initial := encode (LayerLoop.loopStart 0 1 (PreservedStride.weave (lane false) (lane true)))
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl c => AcceptReturn.exit c
      | _ => false
    | _ => false
  let (p,_,_,ok) := (List.range 100000).foldl (fun (p,outer,inner,ok) tick =>
    let (o,i) := classify p
    let a : Fin 2 := if o then (if outer=0 || guessed then 1 else 0)
      else if i && inner%2==0 then 1 else 0
    let u := if finished p then p else step p a
    let v := match u with
      | some (some (s,i,k,t)) =>
        if tick%80=0 then
          let buf := (List.range 175).toArray.map t
          some (some (s,i,k,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,outer+(if o then 1 else 0),inner+(if i then 1 else 0),ok && decide (workHead u<175))) (initial,0,0,true)
  let b k :=
    if 2≤k ∧ k<42 then
      if (k-2)%8=1 then Counter.payload ((1 : ℕ).testBit ((k-2)/8))
      else if (k-2)%8=7 then Counter.payload (total.testBit ((k-2)/8))
      else lane true k
    else lane true k
  match p with
  | some (some (_,_,j,t)) =>
    finished p && ok && j==8 &&
    (List.range 43).all (fun k =>
      if 2≤k ∧ k<42 ∧ (k-2)%8≥2 ∧ (k-2)%8≤6 then true
      else t (4*k+2)==(b k).1 && t (4*k+3)==(b k).2)
  | _ => false

example : test true true 2=true := by native_decide
example : test false false 1=true := by native_decide
example : test true false 1=false := by native_decide
