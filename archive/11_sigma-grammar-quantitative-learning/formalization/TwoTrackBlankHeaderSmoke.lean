import P11.TwoTrackBlankHeader

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def check {n : ℕ} (input : Fin n → Bool) (fs : List (Fin 4 × ℕ)) (stop : ℕ) : Bool :=
  let z : Fin 4 := 1
  let cols := fs.map Prod.fst
  let W := Length.width n
  let M := compile (Wide.bootHeader 2 z cols)
  let p₀ := unboundedStart M (n:=n)
  let fuel := 4*(16*(n*(2*W+4)+3)+n+4+6+Wide.headerSteps W fs)
  let limit := 2*RowStride.maxIndex (W+1) 2+1
  let final := (phaseCodec _).symm
    (aligned (rightPC (rightPC (Wide.headerDone cols))))
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) k =>
    let u := unboundedStep M input p 0
    let v := match u with
    | some (some (s,j,b,t)) =>
      if k%64=0 then
        let buffer := (List.range (limit+6)).toArray.map t
        some (some (s,j,b,fun q => buffer[q]?.getD false))
      else u
    | _ => u
    (v,ok && decide (workHead u≤limit))) (p₀,true)
  match p with
  | some (some (s,i,j,u)) =>
    ok && (s==final) && (i.val==stop) && (j==8) &&
      (List.range (2*4*(W+2))).all (fun p =>
        let k := p/2
        let row := k/4
        let c : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
        let expected :=
          if row=0 ∨ row=W+1 then Counter.marker
          else Counter.payload (((if c.val=0 then n else 0)+Wide.headerSum c fs).testBit (row-1))
        u p==(if p%2=0 then expected.1 else expected.2))
  | _ => false

-- Real input, blank tape: fields 2, 0, 1 ending before a data bit,
-- then the zero-length-header and zero-width cases.
example : check (fun j : Fin 7 => j.val==0 || j.val==1 || j.val==4 || j.val==6)
    [(2,2),(3,0),(2,1)] 7 = true := by native_decide
example : check (fun _ : Fin 0 => false) [] 1 = true := by native_decide
example : check (fun _ : Fin 1 => false) [(2,0)] 2 = true := by native_decide
