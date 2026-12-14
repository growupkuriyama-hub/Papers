import P13.PhysicalPairStep

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace PairCellRegression
private def d (p : Fin 3) (a : Fin 2) : Fin 3 :=
  ⟨(p.val+2*a.val+1)%3,Nat.mod_lt _ (by decide)⟩

private def x : Fin 12→Bool := raw (w:=2) (by decide) d

private def field (p q : Fin 3) (a : Fin 2) (slot : ℕ) : ℕ :=
  match slot with
  | 5 => 4
  | 9 => a.val
  | 10 => p.val
  | 11 => 2
  | 12 => 1
  | 13 => q.val
  | 15 => 7
  | _ => 0

private def board (p q : Fin 3) (a : Fin 2) (j : ℕ) : Symbol :=
  if j=0 ∨ j=65 then marker
  else if j<65 then payload ((field p q a ((j-1)%16)).testBit ((j-1)/16))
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

private def run (tag : Option (Fin (controlSize PairCellSize))) :
    ℕ→UnboundedState (controlSize PairCellSize) 12→UnboundedState (controlSize PairCellSize) 12
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else
    let z := unboundedStep (compile pairCell) x p 0
    run tag k (if k%64=0 then flat z else z)

private def trial (p q : Fin 3) (a : Fin 2) (e₁ e₂ : ℕ) : Bool :=
  let t := board p q a
  let i : Fin 14 := 0
  let tag := ctrl (encode (mapConfig (rightPC (q:=RepeatCellSize))
    (mapConfig (rightPC (q:=3*Wide.size CellWorkSize)) (repeatCellEnd i 0 t))))
  let start := encode (mapConfig leftPC (repeatCellStart i 0 t))
  match run tag 100000 start with
  | some (some (pc,head,_,u)) =>
    let v := fun col => value (List.ofFn (fun r : Fin 4 => u (2*(1+16*r.val+col)+1)))
    some pc==tag && head.val==(q.val*2+a.val)*2+3 && v 14==e₁ && v 8==e₂ && v 15==7
  | _ => false

#guard trial 0 2 1 0 2
#guard trial 1 2 0 2 0
#guard trial 2 1 1 2 1
#guard !(trial 2 1 1 1 2)
#check @physical_pair_step_first

end PairCellRegression
