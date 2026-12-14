import P13.PhysicalCounting.ImplicitPhysicalGraphQuery

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def acceptSource : Program 1 1 := ⟨0,fun _ _ _ _ => .accept⟩

private def checkRecord (mode : DfaRecord) (p z : ℕ) (expected : Bool) : Bool :=
  let A := implicitPhysicalGraphQuery acceptSource (by decide) mode
  let x := fun i : Fin 0 => Fin.elim0 i
  let width := 6
  let cap := 2+128*width
  let before := fun (j : Fin 128) =>
    if j=initZero then 0 else if j=fjDivOneCol ∨ j=implicitRadixWork then 1 else
    if j=implicitStateCount then 6 else if j=initN ∨ j=initM then 36 else
    if j=implicitRadixInput ∨ j=implicitRadixTape then 2 else
    if j=fjReadState then p else if j=fjReadLetter then z else 19
  let t := fun j =>
    if j=1 ∨ j=cap then Counter.marker else if 2≤j ∧ j<cap then
      Counter.payload ((before ⟨(j-2)%128,by omega⟩).testBit ((j-2)/128))
    else blank
  let rec loop (cfg : Config A.control 0) (fuel : ℕ) : Bool :=
    match fuel,cfg with
    | 0,_ => false
    | fuel+1,some (some (pc,i,j,t)) =>
      if j>cap then false else if A.stop pc then
        let ok := fun (col : Fin 128) (v : ℕ) => (List.range width).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        ok implicitStateCount 6 && ok initM 36 && ok graphTransitionCount 19 &&
        ok fjReadState p && ok fjReadLetter z && ok implicitRadixTape 2 &&
        ok fjFinalColumn (if expected then 1 else 0)
      else
        let u := if fuel%160=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt pc i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 0 2 t) 260000

-- Packed state 2 accepts in the next layer. A terminal source
-- cannot go to a different state. The final ordinal is 6*(6-1).
example : checkRecord .transition 2 6 true=true := by native_decide
example : checkRecord .transition 0 7 false=true := by native_decide
example : checkRecord .transition 2 8 true=true := by native_decide
example : checkRecord .finalFlag 30 0 true=true := by native_decide
example : checkRecord .transition 0 7 true=false := by native_decide

#check @implicit_physical_graph_query_first
