import P13.PhysicalCounting.VirtualInputSpec

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

private def msgs : List (Option Bool) := [none,some true,none,some false,some true,none]
private def runCursor (p : ℕ) := foldCursor (fun (_ : Unit) (_ : Option Bool) => ()) (fun _ b => b) (p-1) () .empty msgs

example : ((List.range 5).map (fun i => (runCursor i).inputSymbol i)) =
    [.leftEnd,.bit true,.bit false,.bit true,.rightEnd] := by decide
example : ((runCursor 3).count,(runCursor 3).hit)=(3,some true) := by decide
example : ((runCursor 4).count,(runCursor 4).hit)=(3,none) := by decide
example : Cursor.empty.inputSymbol 0 = .leftEnd ∧ Cursor.empty.inputSymbol 1 = .rightEnd := by decide
example : replayWidth 2 3 1 0 = 16 := by native_decide

#check @transducer_feeder_capacity
