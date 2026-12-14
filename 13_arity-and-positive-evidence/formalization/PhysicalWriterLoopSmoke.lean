import P13.PhysicalWriterLoop

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (payload)

private def stepWriter : SourceWriter 3 1 where
  machine := ⟨0,fun s _ b _ =>
    if s=0 then (if b=payload false then .next 1 (payload true) .stay .stay else .next 2 b .stay .stay)
    else .accept⟩
  emit s _ b _ :=
    if s=0 ∧ b=payload false then some true else if s=1 then some false else none

private def run (start : Bool) : List Bool × Bool :=
  let x : Fin 0→Bool := Fin.elim0
  let W := compileWriter (loopWriter stepWriter (fun p => p=1))
  let s : Config 3 0 := alignedAt 0 0 0 (fun _ => payload start)
  let as := List.replicate 40 (0 : Fin 1)
  (emission (unboundedStep W.machine x) (W.outputAt x) (encode s) as,
    (read (unboundedStep W.machine x) (encode s) as).isNone)

-- The restart point would emit false in the unlinked body; the
-- real restart is silent. The carried tape suppresses a second bit.
#guard run false == ([true],true)
#guard run true == ([],true)
