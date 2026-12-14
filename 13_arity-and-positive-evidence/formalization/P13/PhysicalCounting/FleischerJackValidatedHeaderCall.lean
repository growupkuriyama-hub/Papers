import P13.PhysicalCounting.FleischerJackPreparedContinuation
import P13.PhysicalCounting.FleischerJackSourceParsedValidator

/-! The good return of the actual raw-source validator carries every
register required by the canonical writer. Its continuation can call
that very writer on the retained tape and input head. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

private theorem single_choice_bounded_replay {q N cap : ℕ} (M : Source q 1)
    (x : Fin N→Bool) {p : Config q N} {as : List (Fin 1)}
    (h : BoundedTrace M x cap p as) :
    let c := List.replicate as.length (0 : Fin 2)
    BoundedTrace (singleChoice M 2) x cap p c ∧
      read (TwoTrack.step (singleChoice M 2) x) p c=read (TwoTrack.step M x) p as := by
  induction h with
  | nil hp => exact ⟨.nil hp,rfl⟩
  | @cons p a as hp _ ih =>
    have ha : a=0 := Subsingleton.elim _ _
    subst a
    simp only [List.length_cons,List.replicate_succ,read_cons,singleChoice_step]
    exact ⟨.cons hp (by simpa only [singleChoice_step] using ih.1),ih.2⟩

set_option maxHeartbeats 1000000 in
theorem canonical_source_validated_header_call {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let raw := encodeDfaSource d q₀ final
    let x := listInput raw
    let U := fjHeaderAcceptingWriter
    let K := singleChoice U.machine 2
    let M := compileWriter U
    let cap := preparedCap raw.length
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    ∃ (u : ℕ→Symbol) (ws : List (Row 128)) (j : Fin (raw.length+2)),
      Rows u 128 ws ∧ ws.length=diagnosticRegisterWidth (Length.width raw.length) ∧
      fjPreparedDfaHeader ws n m q₀.val ∧
      j.val=n*(m*tableBitWidth n)+1 ∧
      RawSourcePreparedAccepts (rawSourceValidatorThen K) raw ∧
      (∃ as, Within M.machine x cap (encode (bankAt U.machine.initial j diagnosticOrigin u)) as ∧
        read (unboundedStep M.machine x) (encode (bankAt U.machine.initial j diagnosticOrigin u)) as=none ∧
        emission (unboundedStep M.machine x) (M.outputAt x)
          (encode (bankAt U.machine.initial j diagnosticOrigin u)) as=encodeTableFooter F) := by
  let raw := encodeDfaSource d q₀ final
  let x := listInput raw
  let U := fjHeaderAcceptingWriter
  let K := singleChoice U.machine 2
  let B : DfaSourceFields := ⟨dfaSourceFooter d q₀ final,q₀.val⟩
  have hp : parseSourceFields raw=some B := (parse_source_iff raw B).mpr (encode_source_fields_dfa d q₀ final)
  have hV : ValidSourceFields B := valid_raw_dfa_source hm d q₀ final
  obtain ⟨u,ws,j,hRows,hLen,hL,hR,hQ,hW,hM,hN,hKeep,hPos,hCall⟩ :=
    raw_source_validator_on_parse K hp
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by unfold SourceNumericTemp WidthTemporary; decide) (by decide) (by decide) (by decide) (by decide)
  have hOrdinal : bankNumbers ws fjOutputOrdinal=0 := hKeep fjOutputOrdinal
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by unfold SourceNumericTemp WidthTemporary; decide) (by decide) (by decide) (by decide) (by decide)
  have hHeader : fjPreparedDfaHeader ws n m q₀.val := ⟨hN,hM,hW,hQ,hZero,hOrdinal⟩
  have hRight : u (diagnosticOrigin+1+128*ws.length)=marker := by rw [hLen]; exact hR
  obtain ⟨hEmit,_⟩ := fj_header_writer_binary_exact d q₀ final j u ws hRows hLen hL hRight hHeader
  refine ⟨u,ws,j,hRows,hLen,hHeader,hPos hV,hCall.mpr ⟨hV,?_⟩,hEmit⟩
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  have hCap : preparedCap raw.length=2*cap+1 := rfl
  obtain ⟨as,hBound,hAccept,_⟩ := hEmit
  change Within (compile U.machine) x (preparedCap raw.length)
    (encode (bankAt U.machine.initial j diagnosticOrigin u)) as at hBound
  rw [hCap] at hBound
  obtain ⟨bs,hB,hA⟩ := (bounded_compile_from_iff U.machine x cap
    (bankAt U.machine.initial j diagnosticOrigin u)).mp ⟨as,hBound,hAccept⟩
  obtain ⟨hB',hA'⟩ := single_choice_bounded_replay U.machine x hB
  exact ⟨_,hB',hA'.trans hA⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
