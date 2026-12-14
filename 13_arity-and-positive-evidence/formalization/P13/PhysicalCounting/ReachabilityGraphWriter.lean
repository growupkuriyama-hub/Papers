import P13.PhysicalCounting.ReachabilityGraphBlank
import P13.PhysicalCounting.ReachabilityGraphPrepared
import P13.PhysicalCounting.DeterministicWriterDebit
import P13.PhysicalCounting.FleischerJackStandardEmitter

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def graphBlankWriter := linkWriter graphSilentPrep graphPreparedWriter graphBlankPrepareExit
  (fun _ => graphPreparedWriter.machine.initial)
def graphBlankWriterExit : Fin (virtualControls graphBlankWriter.machine)→Bool :=
  secondExit graphPreparedWriterExit

set_option maxRecDepth 8000 in
theorem graph_blank_writer_first {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    let N := (encodeGraph e start target).length
    let cap := 128+128*diagnosticRegisterWidth (Length.width N)
    let x := listInput (encodeGraph e start target)
    ∃ u pc debit, WriterCall graphBlankWriter x graphBlankWriterExit cap debit
      (TwoTrack.initial graphBlankWriter.machine) (alignedAt pc 0 128 u)
      (encodeDfaSource (step e) (live start) (final target)) := by
  let N := (encodeGraph e start target).length
  let w := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*w
  let x := listInput (encodeGraph e start target)
  obtain ⟨t,ws,as,hRows,hLen,hL,hR,hBank,hE,hB⟩ := graph_blank_prepare_first e start target
  have hSize : n≤N := by dsimp only [N]; rw [encode_graph_length]; omega
  have hW := (graph_output_fit n N (Nat.zero_lt_of_lt start.isLt) hSize).1
  have hFit : N<2^w :=
    (Length.fits_width N).trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold w diagnosticRegisterWidth; omega))
  let pc : Fin (virtualControls graphBlankPrepare) := rightPC (rightPC (Fin.last 1))
  have hPre : WriterCall graphSilentPrep x graphBlankPrepareExit cap as.length
      (TwoTrack.initial graphBlankPrepare) (alignedAt pc 0 128 t) [] :=
    ⟨⟨as,le_rfl,hE,hB,silent_emission graphSilentPrep x _ as (fun _ _ _ _ => rfl)⟩⟩
  have hFrame : StableGraphFrame diagnosticOrigin w n start.val 0 t :=
    ⟨ws,hLen,hRows,hL,hR,hBank⟩
  obtain ⟨u,d,pc',hTail⟩ := graph_prepared_writer_first e start target diagnosticOrigin w t hFrame hW hFit
  have hJoin := WriterCall.link (resume:=fun _ => graphPreparedWriter.machine.initial) 0 hPre hTail
  exact ⟨u,rightPC pc',_,by simpa only [List.nil_append] using hJoin⟩


def graphStandardWriter := compileWriter (acceptWriter graphBlankWriter graphBlankWriterExit)
abbrev graphStandardControl := controlSize (virtualControls graphBlankWriter.machine+1)

set_option maxRecDepth 8000 in
/-- Exact blank-start physical reduction on every canonical explicit
graph. Every branch respects the logarithmic bound, every successful
run writes precisely the canonical DFA, and a polynomial-length
successful run exists. This does not supply implicit input generation. -/
theorem graph_standard_writer_on_canonical {n : ℕ} (e : Fin n→Fin n→Bool)
    (start target : Fin n) :
    let N := (encodeGraph e start target).length
    let x := listInput (encodeGraph e start target)
    let M := graphStandardWriter
    let init := unboundedStart M.machine
    let cap := preparedCap N
    let out := encodeDfaSource (step e) (live start) (final target)
    (∀ bs, Within M.machine x cap init bs) ∧
    (∀ bs, P11.FixedTyping.LabelledGraph.read (unboundedStep M.machine x) init bs=none →
      emission (unboundedStep M.machine x) (M.outputAt x) init bs=out) ∧
    cap+1≤2304*inputBits N+5890 ∧
    ∃ as, as.length+1≤configurationCoefficient 2304 5890 graphStandardControl*(N+1)^(1+1+2304) ∧
      P11.FixedTyping.LabelledGraph.read (unboundedStep M.machine x) init as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) init as=out := by
  let N := (encodeGraph e start target).length
  let U := acceptWriter graphBlankWriter graphBlankWriterExit
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  obtain ⟨u,pc,d,hRun⟩ := graph_blank_writer_first e start target
  have hStart : mapConfig (leftPC (r:=1)) (TwoTrack.initial (n:=N) graphBlankWriter.machine)=
      TwoTrack.initial U.machine := rfl
  have hCap : 2*cap+1=preparedCap N := rfl
  have hEq : 2*cap+1+1=2304*Length.width N+5890 := by
    rw [hCap,prepared_cap_arithmetic]
  obtain ⟨_,hAll,hExact⟩ := hRun.deterministic_accept_small
  obtain ⟨bs,hLen,_,hDone,hOut⟩ := hRun.deterministic_accept_polynomial hEq
  rw [hStart,encode_initial,hCap] at hAll
  rw [hStart,encode_initial] at hExact hDone hOut
  exact ⟨hAll,hExact,fj_standard_emitter_space N,bs,hLen,hDone,hOut⟩

end P13.Diagnostics.ReachabilityDFA
