import P13.PhysicalHeadEquality

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace HeadEqualityRegression

private def fields (a b c d p : ℕ) : ℕ :=
  match p with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def board (a b c d p : ℕ) : Symbol :=
  if p=0 ∨ p=13 then marker
  else if p<13 then payload ((fields a b c d ((p-1)%4)).testBit ((p-1)/4))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def P := compile (compareHeadPair (0 : Fin 4) 1 2 3)
private def x : Fin 0→Bool := Fin.elim0

private def run (tag : Option (Fin (controlSize (HeadEqualSize 4)))) :
    ℕ→UnboundedState (controlSize (HeadEqualSize 4)) 0→UnboundedState (controlSize (HeadEqualSize 4)) 0
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else run tag k (unboundedStep P x p 0)

private def trial (a b c d : ℕ) (f g : Bool) : Bool :=
  let t := board a b c d
  let tag := ctrl (encode (compareHeadOutcome (C:=4) f g (0 : Fin 2) 0 t))
  let start := encode (mapConfig leftPC (Wide.active (ready (0 : Fin 4) false) (0 : Fin 2) 1 t))
  match run tag 1200 start with
  | some (some (pc,_,j,u)) =>
    some pc==tag && j==0 && (List.range 28).all (fun k => u k==pack t k)
  | _ => false

#guard trial 5 5 6 6 false false
#guard trial 5 3 6 6 true false
#guard trial 5 5 6 2 false true
#guard !(trial 5 3 6 2 false false)

#check @compare_head_first
#check @activeRank_eq_fields

end HeadEqualityRegression
