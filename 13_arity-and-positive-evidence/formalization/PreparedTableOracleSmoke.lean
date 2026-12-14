import P13.PhysicalRunningEdgeOracle
import P13.PhysicalRunningEdgeFromRaw
import P13.PhysicalDiagnosticKinds

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace PreparedTableOracleRegression

private def e : Fin CellWorkSize↪Fin 28 :=
  ⟨fun i => ⟨i.val+4,by have hi := i.isLt; change i.val<16 at hi; omega⟩,
    fun a b he => Fin.ext (by have h := congrArg (fun k : Fin 28 => k.val) he; dsimp at h; omega)⟩

private def P : TableQueryLayout 28 :=
  ⟨e,21,24,25,0,23,22,20,1,2,3⟩

private def fld (u v count k : ℕ) : ℕ :=
  match k with
  | 1 => u
  | 2 => v
  | 3 => 7
  | 20 | 22 | 23 | 24 => 1
  | 25 => count
  | 26 => 6
  | _ => 0

private def fixture (u v count p : ℕ) : Symbol :=
  if p=0 ∨ p=85 then marker
  else if p<85 then payload ((fld u v count ((p-1)%28)).testBit ((p-1)/28))
  else blank

private def d (p : Fin 2) (_ : Fin 1) : Fin 2 := ⟨1-p.val,by omega⟩
private def x : Fin 2→Bool := raw (w:=1) (by decide) d

private def doneAt (prog : AlignedRoutine) (p : UnboundedState (controlSize prog.control) 2) : Bool :=
  match p with
  | some (some (pc,i,j,_)) =>
    match phaseCodec prog.control pc with
    | .inl k => prog.stop k && i.val==0 && j==2
    | _ => false
  | _ => false

private def flatten {q : ℕ} (p : UnboundedState q 2) : UnboundedState q 2 :=
  match p with
  | some (some (pc,i,j,t)) =>
    let a := (List.range 172).toArray.map t
    some (some (pc,i,j,fun k => a[k]?.getD false))
  | p => p

private def run (prog : AlignedRoutine) :
    ℕ→UnboundedState (controlSize prog.control) 2→UnboundedState (controlSize prog.control) 2
  | 0,p => p
  | k+1,p => if doneAt prog p then p else
    let z := unboundedStep (compile prog.code) x p 0
    run prog k (if k%64=0 then flatten z else z)

private def trial (scan : Bool) (U V answer : ℕ) : Bool :=
  let prog := preparedTableOracle P scan
  let t := fixture U V (if scan then 1 else 0)
  let p := encode (alignedAt prog.code.initial (n:=2) 0 1 t)
  let result := run prog 130000 p
  match result with
  | some (some (_,_,_,w)) =>
    let read := fun k => value (List.ofFn (fun j : Fin 3 => w (2*(1+28*j.val+k)+1)))
    doneAt prog result && read 3==answer && read 1==U && read 2==V && read 26==6
  | _ => false

#guard trial false 1 0 1
#guard trial true 1 0 1
#guard trial true 1 1 0
#check @prepared_table_oracle
#check @physical_running_edge_first
#check @physical_running_raw_edge_first
#check @kind_guards_ordinal

end PreparedTableOracleRegression
