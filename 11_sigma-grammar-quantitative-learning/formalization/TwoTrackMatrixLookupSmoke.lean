import P11.TwoTrackMatrixLookup

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def edge (i j : Fin 3) : Bool := (i.val==0 && j.val==2) || (i.val==2 && j.val==1)

private def layout (v p : ℕ) : Symbol :=
  if p=1 ∨ p=18 then Counter.marker
  else if 1<p ∧ p<18 then
    let row := (p-2)/4
    let col := (p-2)%4
    Counter.payload ((if col=0 then 3 else if col=2 then v else if col=3 then 7 else 0).testBit row)
  else blank

private def copiedLookup (v : ℕ) (i : Fin 11) (out : Option (InputSymbol × ℕ)) : Bool :=
  let m := compile (Wide.lookup (1 : Fin 4) 2 3)
  let s := unboundedStep m (Wide.flatMatrix edge)
  let fuel := 4*(4*16+i.val+7+(v+1)*(4*16+3))
  let p₀ := encode (Wide.lookupStart (2 : Fin 4) i 2 (layout v))
  let compact := fun (p : UnboundedState _ 9) =>
    match p with
    | some (some (s,i,j,t)) =>
      let bank := (List.range 40).toArray.map t
      some (some (s,i,j,fun x => bank[x]?.getD false))
    | p => p
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) r =>
    let u := s p 0
    (if r%64=0 then compact u else u,ok && decide (workHead u≤37))) (p₀,true)
  ok && match p,out with
  | some none,none => true
  | some (some (s,i,j,t)),some (x,k) =>
    let q : Fin (Wide.size 4+(2+(2+(Wide.size 4+4)))) :=
      rightPC (rightPC (rightPC (rightPC (Counter.symbolPC x))))
    (s==(phaseCodec _).symm (aligned q)) && (i.val==k) && (j==2) &&
      (List.range 40).all (fun p =>
        if 1<p/2 ∧ p/2<18 ∧ (p/2-2)%4=3 then true else t p==pack (layout v) p)
  | _,_ => false

-- The start near the right end does not influence row-major lookup.
example : copiedLookup (Wide.matrixAddress (0 : Fin 3) (2 : Fin 3)) 10
    (some (.bit true,3)) = true := by native_decide
example : copiedLookup (Wide.matrixAddress (2 : Fin 3) (1 : Fin 3)) 0
    (some (.bit true,8)) = true := by native_decide
example : copiedLookup (Wide.matrixAddress (2 : Fin 3) (0 : Fin 3)) 9
    (some (.bit false,7)) = true := by native_decide
example : copiedLookup 10 2 (some (.rightEnd,10)) = true := by native_decide
example : copiedLookup 11 2 none = true := by native_decide
