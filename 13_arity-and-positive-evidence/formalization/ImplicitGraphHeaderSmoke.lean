import P13.PhysicalCounting.ImplicitGraphHeader

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def source : Program 2 1 :=
  ⟨1,fun _ _ _ _ => .accept⟩

-- On an empty source tape with k=0 there are 10 configurations, 100
-- vertices, and the initial configuration has ordinal 6.
example : (dagFirst (n:=0) (k:=0) source).val=6 := by native_decide

private def headerCheck (wantStart : ℕ) : Bool :=
  let w := 8
  let cap := 2+128*w
  let A := implicitHeader
  let x := fun i : Fin 0 => Fin.elim0 i
  let v := fun (k : Fin 128) =>
    if k=initZero then 0 else if k=implicitRadixInput then 2 else
    if k=implicitRadixWork then 1 else if k=implicitRadixTape then 2 else
    if k=implicitMachineCount then 2 else if k=implicitMachineStart then 1 else 13
  let tape := fun p =>
    if p=1 ∨ p=cap then Counter.marker else
    if 2≤p ∧ p<cap then Counter.payload ((v ⟨(p-2)%128,by omega⟩).testBit ((p-2)/128)) else blank
  let rec loop (s : Config A.controls 0) (k : ℕ) : Bool :=
    match k,s with
    | 0,_ => false
    | k+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.exit p then
        let ok := fun (col : Fin 128) (val : ℕ) =>
          (List.range w).all (fun r => t (2+128*r+col.val)==Counter.payload (val.testBit r))
        (i.val==1) && j==1 && t 1==Counter.marker && t cap==Counter.marker &&
        ok implicitStateCount 10 && ok initN 100 && ok initM 100 && ok initW 1 &&
        ok initStartState wantStart && ok fjOutputOrdinal 0 &&
        ok implicitRadixInput 2 && ok implicitRadixWork 1 && ok implicitRadixTape 2
      else
        let t' := if k%96=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun i => data[i]?.getD blank
          else t
        loop (step A.source x (alignedAt p i j t') 0) k
    | _,_ => false
  loop (bankAt A.source.initial 1 1 tape) 320000

example : headerCheck 6=true := by native_decide
example : headerCheck 5=false := by native_decide

#check @implicit_header_first
