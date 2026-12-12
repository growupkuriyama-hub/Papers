import P11.TwoTrackPreparedComplement

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v := if odd then
      (if j=7 then 1 else if j=5 ∨ j=6 then 9 else if j=2 ∨ j=3 ∨ j=4 then 7 else 0)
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

private def classifyLoop (u : Fin (2*LayerLoop.size+1)) : Bool × Bool :=
  match (finSumFinEquiv (m:=2*LayerLoop.size) (n:=1)).symm u with
  | .inr _ => (false,false)
  | .inl r =>
    let w := (finProdFinEquiv (m:=2) (n:=LayerLoop.size)).symm r
    if h : w.1=1 ∧ w.2.val<layerStepSize then classifyLayer ⟨w.2.val,h.2⟩
    else (false,false)

private def classifyTarget (u : Fin readCheckSize) : Bool × Bool :=
  match (finSumFinEquiv (m:=finalTargetSize) (n:=targetCheckSize)).symm u with
  | .inl _ => (false,false)
  | .inr v =>
    match (finSumFinEquiv (m:=4*Wide.size slots) (n:=4*ctl .target+1)).symm v with
    | .inl _ => (false,false)
    | .inr w =>
      match (finSumFinEquiv (m:=4*ctl .target) (n:=1)).symm w with
      | .inr _ => (false,false)
      | .inl c =>
        let r := (finProdFinEquiv (m:=4) (n:=ctl .target)).symm c
        (false,r.1==0 && (Flagged.driver .target false).returned r.1 r.2==some 0)

private def classify {n : ℕ} (s : UnboundedState (controlSize (preparedComplementSize+1)) n) : Bool × Bool :=
  match s with
  | some (some (p,_,_,_)) =>
    match phaseCodec _ p with
    | .inr (.inl (u,_)) =>
      match (finSumFinEquiv (m:=preparedComplementSize) (n:=1)).symm u with
      | .inr _ => (false,false)
      | .inl c =>
        match (finSumFinEquiv (m:=2*LayerLoop.size+1) (n:=readCheckSize)).symm c with
        | .inl v => classifyLoop v
        | .inr v => classifyTarget v
    | _ => (false,false)
  | _ => (false,false)

private def test (z : Fin 2) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun _ _ => false
  let M := compile preparedComplementProgram
  let inp := Wide.graphInput (Wide.graphArc A) (0 : Fin 2) z
  let step := unboundedStep M inp
  let initial := encode (mapConfig leftPC
    (preparedComplementStart 0 1 (PreservedStride.weave (lane false) (lane true))))
  let (p,_,_,ok) := (List.range 120000).foldl (fun (p,outer,inner,ok) tick =>
    let (o,e) := classify p
    let a : Fin 2 := if o then (if outer=1 then 1 else 0)
      else if e && inner%2==1 then 1 else 0
    let u := step p a
    let v := match u with
      | some (some (s,i,k,t)) =>
        if tick%80=0 then
          let buf := (List.range 175).toArray.map t
          some (some (s,i,k,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,outer+(if o then 1 else 0),inner+(if e then 1 else 0),ok && decide (workHead u<175))) (initial,0,0,true)
  p.isNone && ok

example : test 1=true := by native_decide
example : test 0=false := by native_decide
