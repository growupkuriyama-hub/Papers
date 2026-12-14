import P13.PhysicalCounting.FleischerJackMalformedFallback

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

private def raw : List Bool := [true,false,true]

example : ¬Reach (unboundedStep standardDiagnosticMachine (listInput malformedFallbackBits))
    (unboundedStart standardDiagnosticMachine) none := malformed_fallback_target_rejects

example : ∃ as, Within malformedFallbackWriter.machine (listInput raw) 1
    (unboundedStart malformedFallbackWriter.machine) as ∧
    read (unboundedStep malformedFallbackWriter.machine (listInput raw))
      (unboundedStart malformedFallbackWriter.machine) as=none ∧
    emission (unboundedStep malformedFallbackWriter.machine (listInput raw))
      (malformedFallbackWriter.outputAt (listInput raw)) (unboundedStart malformedFallbackWriter.machine) as=
      malformedFallbackBits := by
  obtain ⟨as,_,hB,hA,hOut⟩ := literal_writer_bounded_witness malformedFallbackBits
    (listInput raw) 0 0 (fun _ => (false,false))
  have hStart : encode (bankAt 0 0 0 (fun _ => blank) :
      Config (malformedFallbackBits.length+1) raw.length) =
      unboundedStart malformedFallbackWriter.machine :=
    encode_initial (literalSourceWriter malformedFallbackBits).machine
  rw [←hStart]
  exact ⟨as,hB,hA,hOut⟩
