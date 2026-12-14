import P13.PhysicalWideBit

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace WideBitRegression

private def sourceColumns : Fin 8↪Fin 16 :=
  ⟨fun p => ⟨p.val+2,by have := p.isLt; omega⟩,
    fun a b h => Fin.ext (by have he := congrArg (fun q : Fin 16 => q.val) h; dsimp at he; omega)⟩

private def field (word p : ℕ) : ℕ :=
  match p with
  | 3 | 4 | 8 => 1
  | 5 | 9 => word
  | 13 => 5
  | _ => 0

private def board (word p : ℕ) : Symbol :=
  if p=0 ∨ p=49 then marker
  else if p<49 then payload ((field word ((p-1)%16)).testBit ((p-1)/16))
  else TwoTrack.blank

private def P := compile (wideBit sourceColumns)
private def x : Fin 0→Bool := Fin.elim0

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def flat {q : ℕ} (p : UnboundedState q 0) : UnboundedState q 0 :=
  match p with
  | some (some (s,i,j,t)) =>
    let a := (List.range 104).toArray.map t
    some (some (s,i,j,fun k => a[k]?.getD false))
  | p => p

private def run (tag : Option (Fin (controlSize (WideBitSize sourceColumns)))) :
    ℕ→UnboundedState (controlSize (WideBitSize sourceColumns)) 0→
      UnboundedState (controlSize (WideBitSize sourceColumns)) 0
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else
    let z := unboundedStep P x p 0
    run tag k (if k%64=0 then flat z else z)

private def trial (word : ℕ) (old : Bool) : Bool :=
  let t := board word
  let i : Fin 2 := 0
  let tag := ctrl (encode (wideBitEnd sourceColumns i 0 t old))
  let start := encode (wideBitStart sourceColumns i 0 t)
  match run tag 10000 start with
  | some (some (pc,_,j,u)) =>
    let v := fun col => value (List.ofFn (fun r : Fin 3 => u (2*(1+16*r.val+col)+1)))
    some pc==tag && j==2 && v 13==5 && v 4==2 && v 9==word
  | _ => false

#guard trial 2 true
#guard trial 1 false
#guard !(trial 2 false)
#check @wide_bit_first

end WideBitRegression
