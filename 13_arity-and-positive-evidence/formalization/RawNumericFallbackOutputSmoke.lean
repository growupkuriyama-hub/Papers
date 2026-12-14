import P13.PhysicalCounting.FleischerJackRawWidthFallback

open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.WriteOnlyOutput

private def malformedWidth : DfaSourceFields := ⟨⟨1,1,2,[false,false,true]⟩,0⟩
private def malformedStart : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,1⟩
private def emptyAlphabet : DfaSourceFields := ⟨⟨1,0,1,[true]⟩,0⟩
private def K := literalSourceWriter [true]

private def emitsNegative {q : ℕ} (U : SourceWriter q 1) (B : DfaSourceFields) : Prop :=
  let x := listInput (encodeSourceFields B)
  let M := compileWriter U
  let start := unboundedStart M.machine
  ∃ as, read (unboundedStep M.machine x) start as=none ∧
    emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits

example : emitsNegative (rawLengthWidthWriter K) malformedWidth := by
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ :=
    wrong_width_raw_source_writes_fallback K (parse_encode_source malformedWidth) (by decide) (by decide) (by decide)
  exact ⟨as,hA,hOut⟩

example : emitsNegative (rawLengthDomainWriter true K) malformedStart := by
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ :=
    failed_raw_domain_writes_fallback true K (parse_encode_source malformedStart) (by decide) (by decide)
  exact ⟨as,hA,hOut⟩

example : emitsNegative (rawLengthDomainWriter false K) emptyAlphabet := by
  obtain ⟨⟨as,_,hA,hOut⟩,_⟩ :=
    failed_raw_domain_writes_fallback false K (parse_encode_source emptyAlphabet) (by decide) (by decide)
  exact ⟨as,hA,hOut⟩
