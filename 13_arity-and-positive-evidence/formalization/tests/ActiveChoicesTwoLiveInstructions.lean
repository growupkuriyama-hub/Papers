import P13.PhysicalCounting.ImplicitActiveChoices

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def machine : Program 1 2 :=
  ⟨0,fun _ _ _ a => if a=0 then .next 0 false .right .stay else .next 0 true .stay .stay⟩

private def checkChoices (target : ℕ) (expected : Bool) : Bool :=
  let A := activeChoiceCompare machine 0 .leftEnd true
  let x := fun i : Fin 0 => Fin.elim0 i
  let w := 5
  let cap := 2+128*w
  let v := fun (j : Fin 128) =>
    if j=savedLocalInput ∨ j=initZero then 0 else
    if j=savedLocalWork ∨ j=fjDivOneCol then 1 else
    if j=savedLocalWord then 3 else if j=implicitRadixInput ∨ j=implicitRadixWork then 2 else
    if j=implicitRadixTape then 4 else if j=implicitTargetState then target else
    if j=implicitStateCount then 18 else 7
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
          ok savedLocalInput 0 && ok savedLocalWork 1 && ok savedLocalWord 3 &&
          ok implicitTargetState target && ok implicitStateCount 18 &&
          ok fjFinalColumn (if expected then 1 else 0)
      else
        let u := if fuel%160=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.code x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (alignedAt A.code.initial 0 2 t) 300000

-- First choice: move right and clear work bit. Second choice: keep
-- the *original* heads and word, not the failed first successor.
example : checkChoices 15 true=true := by native_decide
example : checkChoices 9 true=true := by native_decide
example : checkChoices 1 false=true := by native_decide
example : checkChoices 1 true=false := by native_decide

#check @fixed_choice_scan_first
#check @active_choice_compare_first
