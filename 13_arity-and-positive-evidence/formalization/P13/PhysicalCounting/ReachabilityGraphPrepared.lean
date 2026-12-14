import P13.PhysicalCounting.ReachabilityGraphIteration
import P13.PhysicalCounting.FleischerJackPreparedEmitter

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def graphStartWriter := unaryWriter initZero initStartState
def graphPreparedFooter := linkWriter fjPreparedFooter graphStartWriter (footerExit (C:=128))
  (fun _ => graphStartWriter.machine.initial)
def graphPreparedFooterExit :
    Fin (virtualControls graphPreparedFooter.machine)→Bool := secondExit (nodeExit unaryOutputStop)
def graphPreparedWriter := linkWriter preparedGraphPayload graphPreparedFooter preparedGraphPayloadExit
  (fun _ => graphPreparedFooter.machine.initial)
def graphPreparedWriterExit :
    Fin (virtualControls graphPreparedWriter.machine)→Bool := secondExit graphPreparedFooterExit

set_option maxRecDepth 8000 in
theorem graph_prepared_writer_first {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n)
    (b width : ℕ) (t : ℕ→Symbol) (hFrame : StableGraphFrame b width n start.val 0 t)
    (hW : graphDfaWidth n<width) (hFit : (encodeGraph e start target).length<2^width) :
    let x := listInput (encodeGraph e start target)
    ∃ u debit pc, WriterCall graphPreparedWriter x graphPreparedWriterExit
      (b+1+128*width) debit (alignedAt graphPreparedWriter.machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) (encodeDfaSource (step e) (live start) (final target)) := by
  let x := listInput (encodeGraph e start target)
  obtain ⟨v,d,p,hA,ws,hLen,hRows,hL,hR,hBank⟩ :=
    prepared_graph_payload_contract e start target b width t hW hFit hFrame
  subst width
  obtain ⟨w,ys,hB,hDataB,hLenB,_,_,_,hKeepB,hLB,hRB⟩ :=
    footer_writer_call initZero fjFooterStates fjFooterLabels fjOutWidthCol
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      x 0 b v ws (n+1) n (graphDfaWidth n) hBank.zero hBank.outputStates
      hBank.outputLabels hBank.outputWidth hL hRows hR
  have hZ : value (column initZero ys)=0 := (congrArg value
    (hKeepB initZero (by decide) (by decide) (by decide))).trans hBank.zero
  have hS : value (column initStartState ys)=start.val := (congrArg value
    (hKeepB initStartState (by decide) (by decide) (by decide))).trans hBank.startState
  have hR' : w (b+1+128*ys.length)=marker := by rwa [hLenB]
  obtain ⟨u,_,hC,_,_,_,_,_,_⟩ :=
    unary_writer_call initZero initStartState (by decide) x 0 b w ys start.val hZ hS hLB hDataB hR'
  rw [hLenB] at hC
  have hFooter := WriterCall.link (resume:=fun _ => graphStartWriter.machine.initial) 0 hB hC
  have hOut := WriterCall.link (resume:=fun _ => graphPreparedFooter.machine.initial) 0 hA hFooter
  have hEncoding : (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val)++
      ((unaryText (n+1)++unaryText n++unaryText (graphDfaWidth n))++unaryText start.val) =
      encodeDfaSource (step e) (live start) (final target) := by
    simpa only [unaryText,List.append_assoc] using graph_dfa_encoding_exact e start target
  rw [hEncoding] at hOut
  exact ⟨u,_,_,hOut⟩

end P13.Diagnostics.ReachabilityDFA
