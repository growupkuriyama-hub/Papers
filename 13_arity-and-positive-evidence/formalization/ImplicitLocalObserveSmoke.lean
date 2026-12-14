import P13.PhysicalCounting.ImplicitLocalObserve

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def machine : Program 2 1 :=
  ⟨0,fun s x w _ => if s=1 ∧ x=.bit true ∧ w=true then .accept else .reject⟩

private def runCase (s w : ℕ) (bit : Bool) (target : ℕ) (expected : Bool) : Bool :=
  let A := observedControlChoice machine (by decide)
  let x := fun _ : Fin 1 => bit
  let width := 4
  let cap := 2+128*width
  let v := fun (p : Fin 128) =>
    if p=initZero ∨ p=savedLocalWork then 0 else if p=fjDivOneCol ∨ p=savedLocalInput then 1 else
    if p=savedLocalControl then s else if p=savedLocalWord then w else
    if p=implicitRadixInput then 3 else if p=implicitRadixWork then 1 else
    if p=implicitRadixTape then 2 else if p=implicitStateCount then 14 else
    if p=implicitTargetState then target else 5
  let t := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((v ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec loop (cfg : Config A.control 1) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        let ok := fun (col : Fin 128) (v : ℕ) => (List.range width).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        ok savedLocalControl s && ok savedLocalWord w && ok implicitTargetState target &&
        ok fjFinalColumn (if expected then 1 else 0)
      else
        let u := if fuel%160=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 0 2 t) 140000

-- All three live observations jointly determine the actual action.
example : runCase 1 1 true 0 true=true := by native_decide
example : runCase 0 1 true 0 false=true := by native_decide
example : runCase 1 0 true 0 false=true := by native_decide
example : runCase 1 1 false 1 true=true := by native_decide

#check @observed_control_choice_first
