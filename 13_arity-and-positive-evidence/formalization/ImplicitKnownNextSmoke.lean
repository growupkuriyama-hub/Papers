import P13.PhysicalCounting.ImplicitKnownNext

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def bank (I J target : ℕ) (k : Fin 128) : ℕ :=
  if k=initZero then 0 else if k=fjDivOneCol then 1 else
  if k=implicitRadixInput ∨ k=implicitRadixWork then 2 else if k=implicitRadixTape then 4 else
  if k=implicitTargetState then target else
  if k=localWordCols 0 ∨ k=localWordCols 5 then 0 else
  if k=localWordCols 1 ∨ k=localHeadCols 3 then J else
  if k=localWordCols 2 ∨ k=localWordCols 6 ∨ k=localHeadCols 0 then 1 else
  if k=localWordCols 3 ∨ k=localWordCols 7 then 3 else
  if k=localHeadCols 1 then I else if k=localHeadCols 2 ∨ k=localHeadCols 4 then 2 else 7

private def checkKnown (I J target : ℕ) (dj : Direction) (expected : Bool) : Bool :=
  let A := selectedNextCompare 0 false .right dj
  let x := fun i : Fin 0 => Fin.elim0 i
  let w := 5
  let cap := 2+128*w
  let v := bank I J target
  let t := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      Counter.payload ((v ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128))
    else blank
  let rec loop (s : Config A.control 0) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.stop p then
        let ok := fun (col : Fin 128) (v : ℕ) => (List.range w).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==0 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        ok 31 7 && ok implicitTargetState target && ok implicitRadixTape 4 &&
        ok fjFinalColumn (if expected then 1 else 0)
      else
        let u := if fuel%96=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 0 2 t) 180000

-- Actual selected next instruction: clear the work bit, move the
-- recorded input head, repack, and compare against the unchanged target.
example : checkKnown 0 1 15 .stay true=true := by native_decide
example : checkKnown 0 1 14 .stay false=true := by native_decide

-- Separate input and work boundary failures both select reject=1.
example : checkKnown 1 1 1 .stay true=true := by native_decide
example : checkKnown 0 0 1 .left true=true := by native_decide
example : checkKnown 0 0 15 .left true=false := by native_decide

#check @active_candidate_compare_first
#check @selected_next_compare_first
