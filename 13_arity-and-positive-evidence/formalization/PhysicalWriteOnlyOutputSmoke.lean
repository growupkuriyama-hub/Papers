import P13.PhysicalWriteOnlyOutput

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.WriteOnlyOutput

private def source : SourceWriter 2 2 :=
  ⟨⟨0,fun p _ cell _ => if p=0 then .next 1 cell .stay .stay else .accept⟩,
    fun _ _ _ a => some (a.val=1)⟩

private def getOutput (as : List (Fin 2)) : List Bool :=
  let W := compileWriter source
  emission (unboundedStep W.machine Fin.elim0) (W.outputAt Fin.elim0)
    (unboundedStart W.machine : UnboundedState (controlSize 2) 0) as

#guard getOutput [1] == []
#guard getOutput [0,1,0,0,1,0] == [true,false]
#guard getOutput [0,1,0,0,1,0,1,1,1,1] == [true,false]
#check @binary_output_accepts_iff
