import P13.PhysicalAlphabetScan
import P13.MixedRadixFields

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace AlphabetScanRegression

private def selected : Fin CellWorkSize↪Fin 24 :=
  ⟨fun p => ⟨p.val+4,by have := p.isLt; change p.val<16 at this; omega⟩,
    fun a b h => Fin.ext (by have hh := congrArg (fun p : Fin 24 => p.val) h; dsimp at hh; omega)⟩

private def d (p : Fin 3) (a : Fin 2) : Fin 3 :=
  ⟨(p.val+2*a.val+1)%3,Nat.mod_lt _ (by decide)⟩

private def x : Fin 12→Bool := raw (w:=2) (by decide) d

private def field (target₁ target₂ count col : ℕ) : ℕ :=
  match col with
  | 0 => target₁
  | 1 => target₂
  | 2 => 0
  | 9 => 4
  | 13 => count
  | 15 => 2
  | 16 | 17 => 1
  | 21 => 7
  | _ => 0

private def board (target₁ target₂ count p : ℕ) : Symbol :=
  if p=0 ∨ p=97 then marker
  else if p<97 then payload ((field target₁ target₂ count ((p-1)%24)).testBit ((p-1)/24))
  else TwoTrack.blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (p,_,_,_)) => some p
  | _ => none

private def flat {q : ℕ} (p : UnboundedState q 12) : UnboundedState q 12 :=
  match p with
  | some (some (s,i,j,t)) =>
    let a := (List.range 200).toArray.map t
    some (some (s,i,j,fun k => a[k]?.getD false))
  | p => p

private def D := compile (alphabetScan selected 2 0 1)

private def run (tag : Option (Fin (controlSize (TryLetterSize 24)))) :
    ℕ→UnboundedState (controlSize (TryLetterSize 24)) 12→
      UnboundedState (controlSize (TryLetterSize 24)) 12
  | 0,p => p
  | k+1,p => if ctrl p=tag then p else
    let z := unboundedStep D x p 0
    run tag k (if k%64=0 then flat z else z)

private def trial (u v count : ℕ) (hit : Bool) (letter : ℕ) : Bool :=
  let t := board u v count
  let i : Fin 14 := 0
  let state := if hit then tryLetterEnd (C:=24) false false i 0 t else tryLetterEmpty (C:=24) i 0 t
  let tag := ctrl (encode state)
  let start := encode (tryLetterStart (C:=24) i 0 t)
  match run tag 140000 start with
  | some (some (pc,_,j,work)) =>
    let read := fun col => value (List.ofFn (fun k : Fin 4 => work (2*(1+24*k.val+col)+1)))
    some pc==tag && j==0 && read 0==u && read 1==v && read 21==7 &&
      (if hit then read 13==letter else true)
  | _ => false

#guard trial 0 1 2 true 1
#guard trial 1 2 2 true 0
#guard trial 2 2 2 false 0
#guard trial 0 1 0 false 0
#guard !(trial 0 1 1 true 1)

#guard (runningRank (1 : Fin 3) (1 : Fin 3) 2 0 (0 : Fin 2) 1
  (2 : Fin 3) 1 (1 : Fin 3)).val>1
#check @running_rank_split
#check @alphabet_scan_physical_first

end AlphabetScanRegression
