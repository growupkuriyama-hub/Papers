import P13.PhysicalComputedCell

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace IndexedCellRegression
private def d (p : Fin 3) (a : Fin 2) : Fin 3 :=
  ⟨(p.val+2*a.val+1)%3,Nat.mod_lt _ (by decide)⟩

private def x : Fin 12→Bool := raw (w:=2) (by decide) d

private def field (p : Fin 3) (a : Fin 2) (slot : ℕ) : ℕ :=
  match slot with
  | 1 => a.val
  | 2 => 2
  | 3 | 7 => 1
  | 4 => p.val
  | 5 => 4
  | 9 => 7
  | _ => 0

private def board (p : Fin 3) (a : Fin 2) (j : ℕ) : Symbol :=
  if j=0 ∨ j=65 then marker
  else if j<65 then payload ((field p a ((j-1)%16)).testBit ((j-1)/16))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def flat {q : ℕ} (p : UnboundedState q 12) : UnboundedState q 12 :=
  match p with
  | some (some (s,i,j,t)) =>
    let a := (List.range 136).toArray.map t
    some (some (s,i,j,fun k => a[k]?.getD false))
  | p => p

private def run (tag : Option (Fin (controlSize IndexedCellSize))) :
    ℕ→UnboundedState (controlSize IndexedCellSize) 12→UnboundedState (controlSize IndexedCellSize) 12
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else
    let z := unboundedStep (compile indexedCell) x p 0
    run tag k (if k%64=0 then flat z else z)

private def trial (p : Fin 3) (a : Fin 2) (expected : ℕ) : Bool :=
  let t := board p a
  let i : Fin 14 := 0
  let tag := ctrl (encode (mapConfig (rightPC (q:=CellProductSize)) (mapConfig (rightPC (q:=CellProductSize))
    (mapConfig (rightPC (q:=LookupSize CellWorkSize)) (mapConfig (rightPC (q:=2))
      (driveStart (liftDriver cellRegisters blockDriver) 3 i 1 t))))))
  let start := encode (mapConfig leftPC (driveStart cellInner 0 i 1 t))
  match run tag 70000 start with
  | some (some (pc,head,_,u)) =>
    let v := fun col => value (List.ofFn (fun r : Fin 4 => u (2*(1+16*r.val+col)+1)))
    some pc==tag && head.val==(p.val*2+a.val)*2+3 && v 8==expected && v 9==7
  | _ => false

#guard trial 0 1 0
#guard trial 1 0 2
#guard trial 1 1 1
#guard trial 2 1 2
#guard !(trial 1 1 2)
#check @indexed_cell_first

end IndexedCellRegression
