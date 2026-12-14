import P13.PhysicalCounting.FleischerJackRawSourceSyntax

open P13.Diagnostics.Indexed.PhysicalAdapter P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

example : ¬∃ as v, FirstExit blankDfaSource (listInput [false,true,false,false]) blankDfaSourceExit
    (initial blankDfaSource) as v := by
  rw [blank_source_returns_iff_parses]
  decide

example : ∃ as v, FirstExit blankDfaSource (listInput [false,true,false,false,false]) blankDfaSourceExit
    (initial blankDfaSource) as v := by
  rw [blank_source_returns_iff_parses]
  decide
