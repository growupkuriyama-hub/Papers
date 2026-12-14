import P13.PhysicalCounting.FleischerJackFinalReturn
import P13.PhysicalCounting.FleischerJackTransitionReturn

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open TwoTrack

private def flagPC (f : Bool) : Fin (virtualControls fjFinalReadEntry) :=
  rightPC (rightPC (rightPC (rightPC (rightPC (rightPC (Counter.symbolPC (.bit f)))))))

-- The two return codes route to different real bank-publishing arms.
#guard fjFinalReaderBit (flagPC true)
#guard !(fjFinalReaderBit (flagPC false))

-- Every transition invocation prepares even a reused result register.
#guard copyOrigin fjTransitionCopies fjTransitionZero == initZero
#guard copyOrigin fjTransitionCopies fjTransitionWidth == initW
#guard copyOrigin fjTransitionCopies fjNextStateColumn == initZero
#guard copyOrigin fjTransitionCopies fjReadState == fjReadState
