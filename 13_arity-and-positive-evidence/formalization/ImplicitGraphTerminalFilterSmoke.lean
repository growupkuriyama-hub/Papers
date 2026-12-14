import P13.PhysicalCounting.ImplicitGraphTerminalFilter

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def checkTerminal (source : ℕ) (expected : Bool) : Bool :=
  let width := 2
  let cap := 2+128*width
  let Q := activeSourceFilter (constantGraphQuery true)
  let x := fun _ : Fin 1 => false
  let before := fun p =>
    if p=1 ∨ p=cap then Counter.marker else if 2≤p ∧ p<cap then
      let col := (p-2)%128
      let v := if col=initZero.val then 0 else if col=fjDivOneCol.val then 1 else
        if col=implicitSourceState.val then source else 3
      Counter.payload (v.testBit ((p-2)/128))
    else blank
  let rec loop (s : Config Q.control 1) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if Q.stop p then
        let ok := fun (col : Fin 128) (v : ℕ) => (List.range width).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==1 && j==2 && t 1==Counter.marker && t cap==Counter.marker &&
        ok fjFinalColumn (if expected then 1 else 0) && ok fjDivOneCol 1
      else loop (step Q.code x s 0) fuel
    | _,_ => false
  loop (alignedAt Q.code.initial 1 2 before) 5000

example : checkTerminal 0 false=true := by native_decide
example : checkTerminal 1 false=true := by native_decide
example : checkTerminal 2 true=true := by native_decide
example : checkTerminal 0 true=false := by native_decide

#check @active_source_first
