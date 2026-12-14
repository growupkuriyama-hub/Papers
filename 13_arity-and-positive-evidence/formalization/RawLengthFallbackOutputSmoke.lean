import P13.PhysicalCounting.FleischerJackWrongLengthOutput

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.WriteOnlyOutput

private def missingFlag : DfaSourceFields := ⟨⟨1,1,1,[false]⟩,0⟩
private def x := listInput (encodeSourceFields missingFlag)
private def M := compileWriter (rawLengthWriter (literalSourceWriter [true]))

-- The non-error continuation would emit only [true].
-- The real length error routes to the independent fixed table instead.
example : ∃ as, read (unboundedStep M.machine x) (unboundedStart M.machine) as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) (unboundedStart M.machine) as=malformedFallbackBits := by
  obtain ⟨⟨as,_,hAccept,hOutput⟩,_⟩ :=
    malformed_length_writes_fallback (literalSourceWriter [true]) (parse_encode_source missingFlag) (by decide)
  exact ⟨as,hAccept,hOutput⟩
