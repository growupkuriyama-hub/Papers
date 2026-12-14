import P13.PhysicalCounting.OracleSeededWalk

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace OracleSeedRegression

private def layout : Fin 14↪Fin 20 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (congrArg (fun k : Fin 20 => k.val) he)⟩

private def S : SeedSources 20 := ⟨14,15,16,17,18,19⟩
private def prog := seededRawBank layout S

private def field (k : ℕ) : ℕ :=
  match k with
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 9
  | _ => 7

private def board (k : ℕ) : Symbol :=
  if k=0 ∨ k=81 then marker
  else if k<81 then payload ((field ((k-1)%20)).testBit ((k-1)/20))
  else blank

private def doneAt (st : UnboundedState (controlSize prog.control) 0) : Bool :=
  match st with
  | some (some (s,i,j,_)) =>
    match phaseCodec prog.control s with
    | .inl pc => prog.stop pc && i.val==0 && j==2
    | _ => false
  | _ => false

private def flat {q : ℕ} (p : UnboundedState q 0) : UnboundedState q 0 :=
  match p with
  | some (some (pc,i,j,t)) =>
    let a := (List.range 164).toArray.map t
    some (some (pc,i,j,fun k => a[k]?.getD false))
  | p => p

private def run : ℕ→UnboundedState (controlSize prog.control) 0→
    UnboundedState (controlSize prog.control) 0
  | 0,p => p
  | _+1,none => none
  | _+1,some none => some none
  | k+1,p => if doneAt p then p else
    let z := unboundedStep (compile prog.code) Fin.elim0 p 0
    run k (if k%64=0 then flat z else z)

private def test : Bool :=
  let p := run 50000 (encode (alignedAt prog.code.initial (n:=0) 0 1 board))
  match p with
  | some (some (_,_,_,t)) =>
    let rd := fun k => value (List.ofFn (fun j : Fin 4 => t (2*(1+20*j.val+k)+1)))
    doneAt p && (List.range 20).map rd == [1,7,2,3,4,9,0,0,0,0,0,0,0,0,0,1,2,3,4,9]
  | _ => false

#guard test
#check @seed_raw_pair_first
#check @physical_seeded_walk_move

end OracleSeedRegression
