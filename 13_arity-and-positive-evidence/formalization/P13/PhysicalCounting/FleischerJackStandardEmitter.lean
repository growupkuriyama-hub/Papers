import P13.PhysicalCounting.FleischerJackBlankEmitter
import P13.PhysicalTerminalWriter

/-! The fixed binary Fleischer--Jack transducer, with an explicit
accept action, all-branch space (on canonical source encodings),
exact unique accepting output and a polynomial time witness. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjStandardWriter := compileWriter (acceptWriter fjBlankEmitter fjBlankEmitterExit)
abbrev fjStandardControl := controlSize (virtualControls fjBlankEmitter.machine+1)

theorem fj_standard_emitter_exact {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let N := (encodeDfaSource d q₀ final).length
    let x := dfaSourceInput d q₀ final
    let M := fjStandardWriter
    let cap := preparedCap N
    let start := unboundedStart M.machine
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    (∃ as, as.length+1≤configurationCoefficient 2304 5890 fjStandardControl*(N+1)^(1+1+2304) ∧
      Within M.machine x cap start as ∧ read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=encodeTableFooter F) ∧
    (∀ bs, Within M.machine x cap start bs ∧
      (read (unboundedStep M.machine x) start bs=none →
        emission (unboundedStep M.machine x) (M.outputAt x) start bs=encodeTableFooter F)) := by
  let N := (encodeDfaSource d q₀ final).length
  let x := dfaSourceInput d q₀ final
  let U := acceptWriter fjBlankEmitter fjBlankEmitterExit
  obtain ⟨u,pc,e,hRun⟩ := fj_blank_emitter_first d q₀ final
  obtain ⟨as,_,hB,hAccept,hWord⟩ := WriterCall.accept_binary 0 hRun
  have hStart : mapConfig (leftPC (r:=1)) (initial (n:=N) fjBlankEmitter.machine)=initial U.machine := rfl
  have hCap : 2*(128+128*diagnosticRegisterWidth (Length.width N))+1=preparedCap N := rfl
  rw [hStart,encode_initial] at hB hAccept hWord
  rw [hCap] at hB
  obtain ⟨bs,hLen,hBound,hRead,hOutput⟩ := deterministic_short_output fjStandardWriter x hB hAccept hWord
  refine ⟨⟨bs,hLen.trans (physical_prepared_polynomial_card _ _),hBound,hRead,hOutput⟩,?_⟩
  intro cs
  refine ⟨deterministic_within_all _ _ hB hAccept cs,?_⟩
  intro hSuccess
  exact (deterministic_success_output_unique fjStandardWriter x _ cs as hSuccess hAccept).trans hWord

theorem fj_standard_emitter_space (N : ℕ) :
    preparedCap N+1≤2304*inputBits N+5890 := by
  rw [prepared_cap_arithmetic]
  have h : N<2^inputBits N := (show N<N+2 by omega).trans_le (inputBits_covers N)
  have hw := Length.width_min h
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
