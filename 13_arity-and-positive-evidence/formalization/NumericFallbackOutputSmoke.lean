import P13.PhysicalCounting.FleischerJackWrongWidthOutput

open P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

private def bad : DfaSourceFields := ⟨⟨1,1,2,[false,false,true]⟩,1⟩
private def raw := encodeSourceFields bad
private def x := listInput raw
private def next := literalSourceWriter [true]

example : ∃ (t : ℕ→Symbol) (i : Fin (raw.length+2)) (as : List (Fin 1)),
    let U := sourceWidthOutput next
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i diagnosticOrigin t)
    read (unboundedStep M.machine x) start as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits := by
  obtain ⟨t,ws,_,_,i,hRows,hLen,hL,hR,_,hW,_,hN,_,hKeep,_,_⟩ :=
    blank_parsed_source_fields_first (parse_encode_source bad)
  have hz : bankNumbers ws initZero=0 := hKeep initZero (by decide) (by decide) (by decide) (by decide)
  have hn : bankNumbers ws initN=1 := hN
  have hw : bankNumbers ws initW=2 := hW
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ := malformed_width_writes_fallback next x i diagnosticOrigin t ws
    hL hRows (by rwa [hLen]) hz (by rw [hn]; decide) (by rw [hn,hLen]; decide)
    (by rw [hw,hn]; decide)
  exact ⟨t,i,as,hA,hOut⟩

example : ∃ (t : ℕ→Symbol) (i : Fin (raw.length+2)) (as : List (Fin 1)),
    let U := sourceRangeOutput initN initStartState widthScratch next
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i diagnosticOrigin t)
    read (unboundedStep M.machine x) start as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits := by
  obtain ⟨t,ws,_,_,i,hRows,hLen,hL,hR,hQ,_,_,hN,_,_,_,_⟩ :=
    blank_parsed_source_fields_first (parse_encode_source bad)
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ :=
    malformed_range_writes_fallback initN initStartState widthScratch (by decide)
      next x i diagnosticOrigin t ws hL hRows (by rwa [hLen]) (by rw [hQ,hN]; decide)
  exact ⟨t,i,as,hA,hOut⟩
