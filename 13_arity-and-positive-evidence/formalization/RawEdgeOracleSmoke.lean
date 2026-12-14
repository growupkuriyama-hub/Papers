import P13.PhysicalRawEdgeOracle

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace RawEdgeOracleRegression

private def leftLayout : Fin 14↪Fin 54 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b h => Fin.ext (congrArg (fun k : Fin 54 => k.val) h)⟩
private def rightLayout : Fin 14↪Fin 54 :=
  ⟨fun k => ⟨14+k.val,by have := k.isLt; omega⟩,
    fun a b h => Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega)⟩
private def workLayout : Fin CellWorkSize↪Fin 54 :=
  ⟨fun k => ⟨28+k.val,by have H := k.isLt; change k.val<16 at H; omega⟩,
    fun a b h => Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega)⟩
private def L : RunningEdgeLayout 54 :=
  ⟨workLayout,leftLayout,rightLayout,44,45,46,47,48,49,50,51,52⟩

private def prog := rawEdgeOracle L

private def cols (left right p : ℕ) : ℕ :=
  if hp : p<14 then diagnosticInput 1 1 1 left ⟨p,hp⟩
  else if hp : p-14<14 then diagnosticInput 1 1 1 right ⟨p-14,hp⟩
  else match p with
       | 45 | 47 | 49 | 50 | 51 => 1
       | 46 => 2
       | 52 => 5
       | 53 => 7
       | _ => 0

private def board (left right p : ℕ) : Symbol :=
  if p=0 ∨ p=163 then marker
  else if p<163 then payload ((cols left right ((p-1)%54)).testBit ((p-1)/54))
  else blank

private def x : Fin 1→Bool := raw (w:=1) (by decide) (fun (_ : Fin 1) (_ : Fin 1) => 0)

private def doneAt (p : UnboundedState (controlSize prog.control) 1) : Bool :=
  match p with
  | some (some (s,i,j,_)) =>
    match phaseCodec prog.control s with
    | .inl k => prog.stop k && i.val==0 && j==2
    | _ => false
  | _ => false

private def flat {q : ℕ} (p : UnboundedState q 1) : UnboundedState q 1 :=
  match p with
  | some (some (s,i,j,t)) =>
    let a := (List.range 328).toArray.map t
    some (some (s,i,j,fun k => a[k]?.getD false))
  | p => p

private def run : ℕ→UnboundedState (controlSize prog.control) 1→
    UnboundedState (controlSize prog.control) 1
  | 0,p => p
  | _+1,none => none
  | _+1,some none => some none
  | k+1,p => if doneAt p then p else
    let z := unboundedStep (compile prog.code) x p 0
    run k (if k%64=0 then flat z else z)

private def trial (left right answer : ℕ) : Bool :=
  let start := encode (alignedAt prog.code.initial (n:=1) 0 1 (board left right))
  let out := run 650000 start
  match out with
  | some (some (_,_,_,t)) =>
    let read := fun k => value (List.ofFn (fun j : Fin 3 => t (2*(1+54*j.val+k)+1)))
    doneAt out && read 52==answer && read 53==7
  | _ => false

#guard trial 0 1 0
#guard trial 6 0 1
#guard trial 1 2 0
#guard trial 3 2 1
#guard trial 3 3 0
#check @physical_raw_edge_first

end RawEdgeOracleRegression
