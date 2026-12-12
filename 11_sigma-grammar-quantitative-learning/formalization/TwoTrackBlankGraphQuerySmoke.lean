import P11.TwoTrackBlankGraphQuery

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def edge (i j : Fin 2) : Bool := (i.val==1 && j.val==0)

private def check (s t : Fin 2) : Bool :=
  let n := Wide.graphSize s t
  let W := Length.width n
  let M := compile Wide.blankGraphQuery
  let start := unboundedStart M (n:=n)
  let input := Wide.graphInput edge s t
  let fs := Wide.graphFields (2 : Fin 8) 3 4 s t
  let v := Wide.graphOffset s t
  let fuel := 4*(64*(n*(2*W+4)+3)+n+14+Wide.headerSteps W fs
    +1+(2*s.val+1)*(4*(8*W)+3)+1+(v+1)*(4*(8*W)+3))
  let limit := 2*RowStride.maxIndex (W+1) 3+1
  let final : Fin Wide.blankGraphSize :=
    rightPC (rightPC (rightPC (Counter.symbolPC (.bit (edge s t)))))
  let final := (phaseCodec _).symm (aligned final)
  let step := unboundedStep M input
  let (p,ok) := (List.range fuel).foldl (fun (p,ok) k =>
    let u := step p 0
    let u' := match u with
    | some (some (s,i,j,t)) =>
      if k%64=0 then
        let a := (List.range (limit+4)).toArray.map t
        some (some (s,i,j,fun k => a[k]?.getD false))
      else u
    | _ => u
    (u',ok && decide (workHead u≤limit))) (start,true)
  match p with
  | some (some (q,i,j,tape)) =>
    ok && (q==final) && (i.val==(Wide.graphDataAt s t s t).val) && (j==14) &&
      (List.range W).all (fun row =>
        tape (2*(8*(row+1))+1)==n.testBit row &&
        tape (2*(8*(row+1)+1)+1)==false &&
        tape (2*(8*(row+1)+2)+1)==(2 : ℕ).testBit row)
  | _ => false

-- The two tests flip source and target in an asymmetric graph.
example : check 1 0=true := by native_decide
example : check 0 1=true := by native_decide
