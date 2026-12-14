import P13.PhysicalCounting.ReachabilityGraphPrepared
import P13.PhysicalCounting.ReachabilityGraphQueryStream

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

/-- A checked payload writer can be followed by the real footer code
without requiring its state dimension to be reduced to Peano form. -/
def GraphFooterResult {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (stop : Fin q→Bool) (b width : ℕ) (t : ℕ→Symbol) (word : List Bool) : Prop :=
  let V := linkWriter W graphPreparedFooter stop (fun _ => graphPreparedFooter.machine.initial)
  ∃ u debit pc, WriterCall V x (secondExit graphPreparedFooterExit) (b+1+128*width) debit
    (alignedAt V.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u) word

theorem attach_graph_footer {q N n : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (stop : Fin q→Bool) (e : Fin n→Fin n→Bool) (start target : Fin n)
    (b width debit : ℕ) (t v : ℕ→Symbol) (pc : Fin q)
    (payload : WriterCall W x stop (b+1+128*width) debit
      (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) v)
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val))
    (frame : StableGraphFrame b width n start.val (graphDfaBits n) v) :
    GraphFooterResult W x stop b width t (encodeDfaSource (step e) (live start) (final target)) := by
  obtain ⟨ws,hLen,hRows,hL,hR,hBank⟩ := frame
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
  have hOut := WriterCall.link (resume:=fun _ => graphPreparedFooter.machine.initial) 0 payload hFooter
  have hEncoding : (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val)++
      ((unaryText (n+1)++unaryText n++unaryText (graphDfaWidth n))++unaryText start.val) =
      encodeDfaSource (step e) (live start) (final target) := by
    simpa only [unaryText,List.append_assoc] using graph_dfa_encoding_exact e start target
  rw [hEncoding] at hOut
  exact ⟨u,_,_,hOut⟩

set_option maxRecDepth 8000 in
theorem query_prepared_graph_writer_contract {N n : ℕ} (e : Fin n→Fin n→Bool)
    (Q : DfaRecord→AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : ∀ mode, GraphQueryContract (Q mode) x mode e target)
    (b width : ℕ) (t : ℕ→Symbol)
    (hW : graphDfaWidth n<width) (hFit : N<2^width)
    (hFrame : StableGraphFrame b width n start.val 0 t) :
    GraphFooterResult (queryPreparedGraphPayload Q) x (queryPreparedGraphPayloadExit Q)
      b width t (encodeDfaSource (step e) (live start) (final target)) := by
  obtain ⟨v,d,p,payload,frame⟩ := query_prepared_graph_payload_contract e Q x start target
    query b width t hW hFit hFrame
  exact attach_graph_footer (queryPreparedGraphPayload Q) x (queryPreparedGraphPayloadExit Q)
    e start target b width d t v p payload frame

end P13.Diagnostics.ReachabilityDFA
