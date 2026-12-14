import P13.PhysicalCounting.ImplicitActiveRecord

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def machine : Program 2 1 :=
  ⟨0,fun s x w _ => if s=1 ∧ x=.bit true ∧ w=true then .accept else .reject⟩

private def checkActive (s work inputPos target : ℕ) (want : Bool) : Bool :=
  let A := activeRecordCompare machine (by decide)
  let x := fun _ : Fin 1 => true
  let width := 4
  let cap := 2+128*width
  let rank := 2+work+2*(inputPos+3*s)
  let v := fun (j : Fin 128) =>
    if j=initZero then 0 else if j=fjDivOneCol then 1 else
    if j=implicitStateCount then 14 else if j=implicitSourceState then rank else
    if j=implicitRadixInput then 3 else if j=implicitRadixWork then 1 else
    if j=implicitRadixTape then 2 else if j=implicitTargetState then target else 5
  let t := fun p =>
    if p=1 ∨ p=cap then Counter.marker else
    if 2≤p ∧ p<cap then Counter.payload ((v ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128)) else blank
  let rec loop (cfg : Config A.control 1) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        let ok := fun (col : Fin 128) (n : ℕ) => (List.range width).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (n.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
          ok savedLocalInput inputPos && ok savedLocalControl s && ok savedLocalWork 0 &&
          ok savedLocalWord work && ok implicitTargetState target && ok implicitStateCount 14 &&
          ok fjFinalColumn (if want then 1 else 0)
      else
        let u := if fuel%160=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 0 2 t) 180000

-- The decoded source columns begin as junk. The packed rank is the
-- only supplied source configuration, and the input comes from x.
example : checkActive 1 1 1 0 true=true := by native_decide
example : checkActive 1 1 0 0 false=true := by native_decide
example : checkActive 1 1 1 0 false=false := by native_decide

#check @active_unpack_first
#check @active_record_compare_first
