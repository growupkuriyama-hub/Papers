import P13.PhysicalCounting.ImplicitGraphGuards

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def bankWidth : ℕ := 5
private def cap : ℕ := 2+128*bankWidth

private def bankInput (s p z : ℕ) (k : Fin 128) : ℕ :=
  if k=initZero then 0 else if k=fjDivOneCol then 1 else
  if k=initN then s*s else if k=implicitStateCount then s else
  if k=fjReadState then p else if k=fjReadLetter then z else 11

private def tape (v : BankNumbers) (p : ℕ) : Symbol :=
  if p=1 ∨ p=cap then Counter.marker else
  if 2≤p ∧ p<cap then Counter.payload ((v ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128)) else blank

private def play (r : AlignedRoutine) (v : BankNumbers) (d : ℕ)
    (ok : (ℕ→Symbol)→Bool) : Bool :=
  let x := fun _ : Fin 1 => true
  let rec loop (s : Config r.control 1) (k : ℕ) : Bool :=
    match k, s with
    | 0, _ => false
    | k+1, some (some (p,i,j,t)) =>
      if j>cap then false
      else if r.stop p then i.val==1 && j==2 && ok t
      else
        let t' := if k%96=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun i => data[i]?.getD blank
          else t
        loop (step r.code x (alignedAt p i j t') 0) k
    | _, _ => false
  loop (alignedAt r.code.initial 1 2 (tape v)) d

private def agrees (t : ℕ→Symbol) (v : BankNumbers) (cols : List (Fin 128)) : Bool :=
  t 1==Counter.marker && t cap==Counter.marker &&
    cols.all (fun k => (List.range bankWidth).all (fun j =>
      t (2+128*j+k.val)==Counter.payload ((v k).testBit j)))

private def result (r : AlignedRoutine) (p z : ℕ) (yes : Bool) : Bool :=
  let before := bankInput 4 p z
  play r before 250000 (fun t =>
    agrees t (Function.update before fjFinalColumn (if yes then 1 else 0))
      (fjFinalColumn::(List.finRange 128).filter (fun k => decide (GraphCellStable k))))

-- Final flag accepts exactly 4*(4-1). Both adjacent non-final ordinals
-- and the accepting state at an earlier layer must be rejected.
example : result implicitFinal 12 3 true=true := by native_decide
example : result implicitFinal 11 3 false=true := by native_decide
example : result implicitFinal 8 3 false=true := by native_decide

-- A stub that returns true must not bypass the layer test; a stub
-- returning false must not be called on the actual stuttering edge.
example : result (implicitTransition (constantGraphQuery true)) 5 6 false=true := by native_decide
example : result (implicitTransition (constantGraphQuery false)) 5 9 true=true := by native_decide
example : result (implicitTransition (constantGraphQuery true)) 5 10 true=true := by native_decide
example : result (implicitTransition (constantGraphQuery false)) 5 10 false=true := by native_decide
example : result (implicitTransition (constantGraphQuery true)) 5 10 false=false := by native_decide

#check @implicit_decode_first
#check @implicit_graph_final_first
#check @implicit_transition_first
