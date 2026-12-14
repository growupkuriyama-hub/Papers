import P13.PhysicalCounting.FleischerJackRawCellFallback

open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.WriteOnlyOutput

private def badCell : DfaSourceFields := ⟨⟨1,1,1,[true,true]⟩,0⟩
private def x := listInput (encodeSourceFields badCell)
private def K := literalSourceWriter [true,false]
private def M := compileWriter (rawLengthCellsWriter K)

-- All header checks pass; the transition bit is out of range, but
-- the identical true final-state bit is not a transition.
example : ∃ as, read (unboundedStep M.machine x) (unboundedStart M.machine) as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) (unboundedStart M.machine) as=malformedFallbackBits := by
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ := wrong_cells_raw_source_writes_fallback K
    (parse_encode_source badCell) (by decide) (by decide) (by decide) (by decide)
  exact ⟨as,hA,hOut⟩
