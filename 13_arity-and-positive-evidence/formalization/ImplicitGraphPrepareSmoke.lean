import P13.PhysicalCounting.ImplicitGraphPrepare

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def source : Program 1 1 := ⟨0,fun _ _ _ _ => .accept⟩
private def emptyInput (i : Fin 0) : Bool := Fin.elim0 i

-- Instantiate the actual blank run at the empty input, with a width
-- computed before the virtual graph exists. This is a proof-level
-- instantiation, not a native simulation of the large padded bank.
example : ∃ u out, Wide.Rows u 128 out ∧ out.length=34 ∧
    GraphPayloadBank out 36 2 0 ∧ ImplicitQueryMetadata out 1 0 0 ∧
    GraphBootTrace (blankImplicitBank 0 0 0) (blankImplicitExit 0 0 0)
      (implicitHeaderArity 1 0 0 0) emptyInput diagnosticOrigin 34 u := by
  obtain ⟨u,out,hRows,hLen,_,_,hPayload,hMeta,h⟩ :=
    blank_implicit_prepare_first source emptyInput 0 0 0 (by decide)
  have hk : logarithmicCut 0 0 0=0 := by simp [logarithmicCut]
  have hv : width 1 0 (logarithmicCut 0 0 0)=36 := by simpa only [hk] using (show width 1 0 0=36 by rfl)
  have hs : (dagFirst (n:=0) (k:=logarithmicCut 0 0 0) source).val=2 := by rw [hk,implicit_start_ordinal]; rfl
  simp only [hv,hs] at hPayload
  simp only [hk] at hMeta
  exact ⟨u,out,hRows,hLen,hPayload,hMeta,h⟩

private def radixCheck (N slope slack wantedRadix wantedPow : ℕ) : Bool :=
  let A := implicitRadices 3 2 slope slack
  let x := fun i : Fin N => i.val%2==0
  let w := 5
  let cap := 2+128*w
  let t := fun p =>
    if p=1 ∨ p=cap then Counter.marker else
    if 2≤p ∧ p<cap then
      Counter.payload ((if (p-2)%128=0 then N else 0).testBit ((p-2)/128))
    else blank
  let rec loop (s : Config A.controls N) (fuel : ℕ) : Bool :=
    match fuel,s with
    | 0,_ => false
    | fuel+1,some (some (p,i,j,t)) =>
      if j>cap then false else if A.exit p then
        let ok := fun (col : Fin 128) (v : ℕ) => (List.range w).all (fun r =>
          t (2+128*r+col.val)==Counter.payload (v.testBit r))
        i.val==N+1 && j==1 && t 1==Counter.marker && t cap==Counter.marker &&
        ok initZero 0 && ok implicitRadixInput (N+2) &&
        ok implicitMachineCount 3 && ok implicitMachineStart 2 &&
        ok implicitRadixWork wantedRadix && ok implicitRadixTape wantedPow
      else
        let u := if fuel%96=0 then
          let data := (List.range (cap+2)).toArray.map t
          fun j => data[j]?.getD blank
          else t
        loop (step A.source x (alignedAt p i j u) 0) fuel
    | _,_ => false
  loop (bankAt A.source.initial ⟨N+1,by omega⟩ 1 t) 200000

example : radixCheck 0 1 0 2 4=true := by native_decide
example : radixCheck 3 1 0 4 16=true := by native_decide
example : radixCheck 3 1 0 3 8=false := by native_decide

#check @blank_implicit_bank_first
#check @implicit_radices_first
#check @blank_implicit_prepare_first
