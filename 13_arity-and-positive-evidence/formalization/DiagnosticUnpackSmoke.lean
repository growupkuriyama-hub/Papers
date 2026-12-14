import P13.PhysicalDiagnosticRawDecode
import P13.PhysicalGuardPorts

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace DiagnosticUnpackRegression

private def width := 7
private def cap := (1+14*width)
private def board (n m b raw p : ℕ) : Symbol :=
  if p=0 ∨ p=cap then marker
  else if p<cap then payload ((diagnosticInput n m b raw ⟨(p-1)%14,by omega⟩).testBit ((p-1)/14))
  else blank

private def targetState (prog : AlignedRoutine) (z : UnboundedState (controlSize prog.control) 0) : Bool :=
  match z with
  | some (some (s,_,j,_)) =>
    match phaseCodec prog.control s with
    | .inl p => prog.stop p && j==2
    | _ => false
  | _ => false

private def flat {q : ℕ} (C : ℕ) (p : UnboundedState q 0) : UnboundedState q 0 :=
  match p with
  | some (some (s,i,j,t)) =>
    let a := (List.range (2*C+2)).toArray.map t
    some (some (s,i,j,fun k => a[k]?.getD false))
  | p => p

private def run (prog : AlignedRoutine) (cap : ℕ) :
    ℕ→UnboundedState (controlSize prog.control) 0→UnboundedState (controlSize prog.control) 0
  | 0,p => p
  | k+1,p => if targetState prog p then p else
    let z := unboundedStep (compile prog.code) Fin.elim0 p 0
    run prog cap k (if k%64=0 then flat cap z else z)

private def trial (n m b raw : ℕ) (expected : List ℕ×ℕ) : Bool :=
  let p := encode (alignedAt diagnosticProgram.code.initial (n:=0) 0 1 (board n m b raw))
  let out := run diagnosticProgram cap 170000 p
  match out with
  | some (some (_,_,_,work)) =>
    let values : Fin 14→ℕ := fun col =>
      value (List.ofFn (fun k : Fin 7 => work (2*(1+14*k.val+col.val)+1)))
    targetState diagnosticProgram out && diagnosticDigits values == expected
  | _ => false

#guard diagnosticDigits (diagnosticModel 2 2 1 43 7).1 == ([1,1,0,1,0,1,0,0],0)
#guard trial 2 2 1 11 ([1,1,0,1,0,0,0,0],0)
#guard trial 1 1 1 5 ([1,0,0,0,0,0,0,0],2)
#guard diagnosticDigits (diagnosticModel 2 2 1 11 7).1 != ([1,1,0,0,0,0,0,0],0)
private def selection : Fin 14↪Fin 16 :=
  ⟨fun k => ⟨k.val+1,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (by have h := congrArg (fun p : Fin 16 => p.val) he; dsimp at h; omega)⟩

private def rawProg := rawDiagnosticRunning selection 0
private def wideFixture (p : ℕ) : Symbol :=
  if p=0 ∨ p=81 then marker
  else if p<81 then
    let col := (p-1)%16
    let field := if col=0 then 2 else if col=15 then 7
      else if h : col-1<14 then diagnosticInput 2 2 1 13 ⟨col-1,h⟩ else 0
    payload (field.testBit ((p-1)/16))
  else blank

private def wideTrial : Bool :=
  let start := encode (alignedAt rawProg.code.initial (n:=0) 0 1 wideFixture)
  let out := run rawProg 81 140000 start
  match out with
  | some (some (_,_,_,work)) =>
    let read := fun col => value (List.ofFn (fun k : Fin 5 => work (2*(1+16*k.val+col)+1)))
    targetState rawProg out && read 0==2 && read 15==7 &&
      diagnosticDigits (fun col => read (selection col).val) == ([1,1,0,1,0,0,0,0],0)
  | _ => false

#guard wideTrial
#check @diagnostic_unpack_physical
#check @raw_diagnostic_running_first
#check @physical_running_pair_decode
#check @decoded_ports_exact


end DiagnosticUnpackRegression
