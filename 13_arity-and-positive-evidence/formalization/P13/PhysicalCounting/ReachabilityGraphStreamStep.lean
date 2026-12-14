import P13.PhysicalCounting.ReachabilityGraphStreamGuard

namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P13.Diagnostics.Indexed.PhysicalAdapter

theorem second_exit_at_right {q r : ℕ} (g : Fin r → Bool) (p : Fin r) :
    secondExit (q := q) g (rightPC p) = g p := by
  simp only [secondExit, rightPC, Equiv.symm_apply_apply]

theorem link_aligned_silent {q r n cap cap' d d' : ℕ}
    (W : SourceWriter q 1) (V : SourceWriter r 1) (f : Fin q→Bool) (g : Fin r→Bool)
    (x : Fin n→Bool) (i : Fin (n+2)) (j : ℕ) (t v u : ℕ→Symbol)
    (p : Fin q) (s : Fin r) (bit : Bool) (hc : cap'=cap)
    (h : WriterCall W x f cap d
      (alignedAt W.machine.initial i j t) (alignedAt p i j v) [bit])
    (k : WriterCall V x g cap' d'
      (alignedAt V.machine.initial i j v) (alignedAt s i j u) []) :
    let resume : Fin q→Fin r := fun _ => V.machine.initial
    let U := linkWriter W V f resume
    WriterCall U x (secondExit g) cap (d+d'+1)
      (alignedAt U.machine.initial i j t) (alignedAt (rightPC s) i j u) [bit] := by
  subst cap'
  exact WriterCall.link (resume := fun _ => V.machine.initial) 0 h k

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

theorem graph_cycle_right_again (mode : DfaRecord) (p : Fin (graphCycleTest mode).control) :
    graphCycleAgain mode (rightPC (rightPC p)) = graphMoreTag mode p :=
  (second_exit_at_right _ (rightPC p)).trans (second_exit_at_right _ p)

theorem graph_cycle_right_done (mode : DfaRecord) (p : Fin (graphCycleTest mode).control) :
    graphCycleDone mode (rightPC (rightPC p)) = graphDoneTag mode p :=
  (second_exit_at_right _ (rightPC p)).trans (second_exit_at_right _ p)

theorem graph_payload_cycle_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hBank : GraphPayloadBank ws n start.val idx) (hIn : GraphIndexIn mode n idx)
    (hW : graphDfaWidth n<ws.length) (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := listInput (encodeGraph e start target)
    ∃ u out debit pc, WriterCall (graphPayloadCycle mode) x
        (fun k => graphCycleAgain mode k || graphCycleDone mode k) (b+1+128*ws.length)
        debit (alignedAt (graphPayloadCycle mode).machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
        [graphDfaDigit e target idx] ∧
      graphCycleAgain mode pc=decide (idx+1≠graphLoopStop mode n) ∧
      graphCycleDone mode pc=decide (idx+1=graphLoopStop mode n) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n start.val (idx+1) := by
  let x := listInput (encodeGraph e start target)
  obtain ⟨v,rows,d,p,hP,hData,hLen,hLeft,hRight,hStage⟩ :=
    graph_payload_bit_first mode e start target idx b t ws hBank hIn hW hFit hL hRows hR
  have hIn' := ((graph_index_range mode n idx).mp hIn).2
  have hRight' := congrArg (fun k : ℕ => v (b+1+128*k)) hLen
  have hRight'' := hRight'.trans hRight
  obtain ⟨u,out,s,d',hA,hMore,hDone,hData',hLen',hLeft',hRight',hBank'⟩ :=
    graph_after_first mode x 0 b v rows n start.val idx hStage hIn' hLeft hData hRight''
  have hCap := congrArg (fun k : ℕ => b+1+128*k) hLen
  have hC := link_aligned_silent (graphOrdinalBitWriter mode) (graphCycleAfter mode)
    (graphOrdinalBitExit mode) (graphCycleAfterExit mode)
    x 0 (b+1) t v u p (rightPC s) (graphDfaDigit e target idx) hCap hP hA
  refine ⟨u,out,d+d'+1,rightPC (rightPC s),?_,(graph_cycle_right_again mode s).trans hMore,
    (graph_cycle_right_done mode s).trans hDone,hData',hLen'.trans hLen,hLeft',?_,hBank'⟩
  · rw [graph_cycle_exit_partition mode]
    exact hC
  · exact (congrArg u hCap).symm.trans hRight'

end P13.Diagnostics.ReachabilityDFA
