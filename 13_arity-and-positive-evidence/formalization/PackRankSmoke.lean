import P13.PhysicalPackRank

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace PackRankRegression

private def data (s I J word : ℕ) (c : Fin 8) : ℕ :=
  match c.val with
  | 1 => s
  | 2 => 3
  | 3 => I
  | 4 => 2
  | 5 => J
  | 6 => 4
  | 7 => word+2
  | _ => 0

private def tape (s I J word p : ℕ) : Symbol :=
  if p=0 ∨ p=57 then marker
  else if p<57 then
    payload ((data s I J word ⟨(p-1)%8,Nat.mod_lt _ (by decide)⟩).testBit ((p-1)/8))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def run {q n : ℕ} (M : Program q 1) (x : Fin n→Bool) (tag : Option (Fin q)) :
    ℕ → UnboundedState q n → UnboundedState q n
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else run M x tag k (unboundedStep M x p 0)

private def trial (s I J word expected : ℕ) : Bool :=
  let t := tape s I J word
  let i : Fin 3 := 0
  let tag := ctrl (encode (mapConfig (rightPC (q:=PackSize)) (mapConfig (rightPC (q:=PackSize))
    (driveStart packWord 2 i 1 t))))
  let p := run (compile packRankProgram) (fun (_ : Fin 1) => false) tag 50000
    (encode (mapConfig leftPC (driveStart packInput 0 i 1 t)))
  match p with
  | some (some (pc,_,_,bits)) =>
    some pc==tag && value (List.ofFn (fun r : Fin 7 => bits (2*(1+8*r.val+7)+1)))==expected
  | _ => false

#guard trial 1 2 1 3 49
#guard trial 0 0 0 0 2
#guard !(trial 1 2 1 3 48)
#check @compiled_pack_rank

end PackRankRegression
