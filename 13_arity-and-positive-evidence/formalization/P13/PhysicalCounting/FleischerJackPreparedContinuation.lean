import P13.PhysicalCounting.FleischerJackWrongLengthOutput

/-! A canonical source writer ready to enter from a validated bank.
It only consumes the original read-only DFA tape, its four preserved
header values, and the zero and output-ordinal registers. The writer
does not need to repeat blank allocation or parse the footer again. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjPreparedDfaHeader (ws : List (Row 128)) (n m q : ℕ) : Prop :=
  bankNumbers ws initN=n ∧ bankNumbers ws initM=m ∧
  bankNumbers ws initW=tableBitWidth n ∧ bankNumbers ws initStartState=q ∧
  bankNumbers ws initZero=0 ∧ bankNumbers ws fjOutputOrdinal=0

def fjHeaderPrepare := link fjDimensionBank.source normalizeQueryHeads fjDimensionBank.exit
  (fun _ => normalizeQueryHeads.initial)

def fjHeaderPrepareExit : Fin (virtualControls fjHeaderPrepare)→Bool := secondExit queryHeadsExit

def fjHeaderPrepSilent := silentSourceWriter fjHeaderPrepare

def fjHeaderEmitter := linkWriter fjHeaderPrepSilent fjPreparedEmitter fjHeaderPrepareExit
  (fun _ => fjPreparedEmitter.machine.initial)

def fjHeaderEmitterExit : Fin (virtualControls fjHeaderEmitter.machine)→Bool :=
  secondExit fjPreparedEmitterExit

set_option maxHeartbeats 1600000 in
theorem fj_header_prepare_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (j : Fin ((encodeDfaSource d q₀ final).length+2))
    (tA : ℕ→Symbol) (wA : List (Row 128))
    (hDataA : Rows tA 128 wA) (hLenA : wA.length=diagnosticRegisterWidth (Length.width (encodeDfaSource d q₀ final).length))
    (hLA : tA diagnosticOrigin=marker) (hRA : tA (diagnosticOrigin+1+128*wA.length)=marker)
    (hHeader : fjPreparedDfaHeader wA n m q₀.val) :
    let N := (encodeDfaSource d q₀ final).length
    let w := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*w
    let x := dfaSourceInput d q₀ final
    ∃ t ws as, Rows t 128 ws ∧ ws.length=w ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      FjSourceRegisters ws n m q₀.val ∧ FjPayloadRegisters ws n m 0 ∧
      FirstExit fjHeaderPrepare x fjHeaderPrepareExit (bankAt fjHeaderPrepare.initial j diagnosticOrigin tA) as
        (mapConfig rightPC (mapConfig rightPC (advanceAt (Fin.last 1) 0 128 t))) ∧
      BoundedTrace fjHeaderPrepare x cap (bankAt fjHeaderPrepare.initial j diagnosticOrigin tA) as := by
  let N := (encodeDfaSource d q₀ final).length
  let w := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*w
  let x := dfaSourceInput d q₀ final
  let b := diagnosticOrigin
  obtain ⟨hState,hAlpha,hWidth,hPC,hZA,hOA⟩ := hHeader
  obtain ⟨_,hS,hAl,hP,hWI,hWO⟩ := fj_workspace_bounds d q₀ final
  have hn : 0<n := Nat.zero_lt_of_lt q₀.isLt
  obtain ⟨tB,wB,bs,pB,hDataB,hLenB,hLB,hRB,hCount,hLetters,hWidthB,hStride,hPayload,
      hReset0,hReset1,hLast,hOne,hKeepB,hEB,hBB⟩ :=
    fj_dimension_bank_first x j b tA wA n m hn hState hAlpha hZA
      (by rwa [hLenA]) (by rwa [hLenA]) (by rwa [hLenA]) (by rwa [hLenA]) hLA hDataA hRA
  have hSource : FjSourceRegisters wB n m q₀.val :=
    ⟨(hKeepB _ (by unfold FjDimensionTemp; decide)).trans hState,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hAlpha,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hWidth,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hPC,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hZA,hOne⟩
  have hRegisters : FjPayloadRegisters wB n m 0 :=
    ⟨hStride,hWidthB,hPayload,hReset0,hReset1,hLast,
      (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hOA,hCount,hLetters⟩
  rw [hLenA] at hRB hBB
  have hc : b+1≤cap := by change 128≤128+128*w; omega
  obtain ⟨cs,_,hCS,hCE⟩ := query_heads_return x j b tB hc
  have hMid : resumeConfig (fun (_ : Fin fjDimensionBank.controls) => normalizeQueryHeads.initial)
      (bankAt pB j b tB)=mapConfig leftPC (Counter.rewindConfig 0 j b tB) := rfl
  have hLastExit := linked_first_exit fjDimensionBank.source normalizeQueryHeads fjDimensionBank.exit queryHeadsExit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hEB (hMid.symm ▸ hCE)
  obtain ⟨hLastB,_⟩ := hEB.chain_bounded fjDimensionBank.source normalizeQueryHeads fjDimensionBank.exit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hBB (hMid.symm ▸ hCS)
  exact ⟨tB,wB,_,hDataB,hLenB.trans hLenA,hLB,hRB,hSource,hRegisters,hLastExit,hLastB⟩

theorem fj_header_emitter_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (j : Fin ((encodeDfaSource d q₀ final).length+2))
    (tA : ℕ→Symbol) (wA : List (Row 128))
    (hDataA : Rows tA 128 wA) (hLenA : wA.length=diagnosticRegisterWidth (Length.width (encodeDfaSource d q₀ final).length))
    (hLA : tA diagnosticOrigin=marker) (hRA : tA (diagnosticOrigin+1+128*wA.length)=marker)
    (hHeader : fjPreparedDfaHeader wA n m q₀.val) :
    let N := (encodeDfaSource d q₀ final).length
    let cap := 128+128*diagnosticRegisterWidth (Length.width N)
    let x := dfaSourceInput d q₀ final
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    ∃ u pc debit, WriterCall fjHeaderEmitter x fjHeaderEmitterExit cap debit
      (bankAt fjHeaderEmitter.machine.initial j diagnosticOrigin tA) (alignedAt pc 0 128 u) (encodeTableFooter F) := by
  let N := (encodeDfaSource d q₀ final).length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let x := dfaSourceInput d q₀ final
  obtain ⟨t,ws,as,hRows,hLen,hL,hR,hS,hP,hE,hB⟩ :=
    fj_header_prepare_first d q₀ final j tA wA hDataA hLenA hLA hRA hHeader
  obtain ⟨hFit,hSize,_,_,hWI,hWO⟩ := fj_workspace_bounds d q₀ final
  let pc : Fin (virtualControls fjHeaderPrepare) := rightPC (rightPC (Fin.last 1))
  have hPre : WriterCall fjHeaderPrepSilent x fjHeaderPrepareExit cap as.length
      (bankAt fjHeaderPrepare.initial j diagnosticOrigin tA) (alignedAt pc 0 128 t) [] :=
    ⟨⟨as,le_rfl,hE,hB,silent_source_emission fjHeaderPrepare x _ as⟩⟩
  obtain ⟨u,pc',d',hWriter⟩ :=
    fj_prepared_emitter_first d q₀ final diagnosticOrigin t ws hS hP (by rwa [hLen]) (by rwa [hLen])
      (by rwa [hLen]) (by rwa [hLen]) hL hRows (by rwa [hLen])
  rw [hLen] at hWriter
  have hLink := WriterCall.link (resume:=fun _ => fjPreparedEmitter.machine.initial) 0 hPre hWriter
  exact ⟨u,rightPC pc',as.length+d'+1,hLink⟩

def fjHeaderAcceptingWriter := acceptWriter fjHeaderEmitter fjHeaderEmitterExit

theorem fj_header_writer_binary_exact {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (j : Fin ((encodeDfaSource d q₀ final).length+2))
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hRows : Rows t 128 ws) (hLen : ws.length=diagnosticRegisterWidth (Length.width (encodeDfaSource d q₀ final).length))
    (hL : t diagnosticOrigin=marker) (hR : t (diagnosticOrigin+1+128*ws.length)=marker)
    (hHeader : fjPreparedDfaHeader ws n m q₀.val) :
    let cap := preparedCap (encodeDfaSource d q₀ final).length
    let x := dfaSourceInput d q₀ final
    let M := compileWriter fjHeaderAcceptingWriter
    let start := encode (bankAt fjHeaderAcceptingWriter.machine.initial j diagnosticOrigin t)
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    (∃ as, Within M.machine x cap start as ∧ read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=encodeTableFooter F) ∧
    (∀ bs, Within M.machine x cap start bs ∧
      (read (unboundedStep M.machine x) start bs=none →
        emission (unboundedStep M.machine x) (M.outputAt x) start bs=encodeTableFooter F)) := by
  let x := dfaSourceInput d q₀ final
  let M := compileWriter fjHeaderAcceptingWriter
  obtain ⟨u,pc,debit,hRun⟩ := fj_header_emitter_first d q₀ final j t ws hRows hLen hL hR hHeader
  obtain ⟨as,_,hBound,hAccept,hWord⟩ := WriterCall.accept_binary 0 hRun
  refine ⟨⟨as,hBound,hAccept,hWord⟩,fun bs => ⟨deterministic_within_all _ _ hBound hAccept bs,?_⟩⟩
  intro hB
  exact (deterministic_success_output_unique M x _ bs as hB hAccept).trans hWord

end P13.Diagnostics.Indexed.PhysicalAdapter
