import P11.TwoTrackBlankWalk

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def edge (b : Bool) (x y : Fin 2) : Bool := b && x==1 && y==0

private def check (b : Bool) (a : Fin 2) : Bool :=
  let s : Fin 2 := 1
  let t : Fin 2 := 0
  let M := compile blankWalk
  let inp := Wide.graphInput (Wide.graphArc (edge b)) s t
  let step := unboundedStep M inp
  let limit := 2*bootWalkBound (Length.width (Wide.graphSize s t))+1
  let (p,ok) := (List.range 50000).foldl (fun (p,ok) tick =>
    let u := step p a
    let r := match u with
      | some (some (s,i,j,t)) =>
        if tick%72=0 then
          let buf := (List.range (limit+1)).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (r,ok && decide (workHead u≤limit))) (unboundedStart M,true)
  p.isNone && ok

example : check true 0=true := by native_decide
example : check false 0=false := by native_decide
example : check true 1=false := by native_decide

example : Accepts (compile blankWalk) (Wide.graphInput (Wide.graphArc (edge true)) 1 0)
    (2*bootWalkBound (Length.width (Wide.graphSize (1 : Fin 2) 0))+1) :=
  (blank_walk_iff (edge true) 1 0).mpr (Relation.ReflTransGen.single rfl)
