import P13.PhysicalCounting.VirtualPreparedClosure

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape.TwoTrack.CommandLoop

private def downstream : BinaryWriter 1 2 where
  machine := ⟨0,fun _ _ _ a => if a=0 then .reject else .accept⟩
  emit _ _ _ a := if a=0 then none else some false

private def noInput : Fin 0→Bool := Fin.elim0
private def initialDown : Live 1 0 0 := (0,0,0,0)

example : PackedWrites downstream noInput (some (some initialDown)) [false] :=
  ⟨[1],rfl,rfl⟩

example : ProtocolRun (scheduleNext downstream noInput) (scheduleEmit downstream noInput)
    (.choose initialDown) [false] :=
  packed_writes_choose downstream noInput initialDown [false] ⟨[1],rfl,rfl⟩

example : routeChoice (choosePhase (c:=2)) 0 (1 : Fin 2)=.next (packetPhase 1) .stay .stay := rfl
example : controllerEmit (packetPhase (0 : Fin 2)) 2=some true := rfl
example : controllerEmit (statusPhase (c:=2)) 2=none := rfl

#check @prepared_composition
#check @composed_protocol
