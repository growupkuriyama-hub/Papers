import P13.PhysicalCounting.FleischerJackPayloadLoop

open P11.Complexity.WorkTape.TwoTrack.Wide
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def returnPC (b : Bool) : Fin fjCycleTest.control :=
  let D := guardDriver initZero fjCycleGuardPlan
  let p := guardReturn fjCycleGuardPlan b
  drivePC p ((D.cmd p).macro (c:=1)).initial

-- No restart after the physical equality guard sees the total.
#guard fjMoreTag (returnPC true) && !fjFinishTag (returnPC true)
#guard !fjMoreTag (returnPC false) && fjFinishTag (returnPC false)
#guard fjPayloadTail (fun k => k%2==1) 2 0 == []
#guard fjPayloadTail (fun k => k%2==1) 3 4 == [true,false,true,false]
