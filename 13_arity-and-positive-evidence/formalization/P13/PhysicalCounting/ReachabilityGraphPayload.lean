import P13.PhysicalCounting.ReachabilityGraphDecode

/-! A bit at the real running ordinal, starting and ending aligned.
The fixed first-stage payload writer does not take the destination,
the output bit, or an edge oracle from its caller. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

structure GraphPayloadBank (ws : List (Row 128)) (n start idx : ℕ) : Prop where
  stateCount : bankNumbers ws initN=n
  alphabetCount : bankNumbers ws initM=n
  inputWidth : bankNumbers ws initW=1
  startState : bankNumbers ws initStartState=start
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws fjDivOneCol=1
  outputStates : bankNumbers ws fjFooterStates=n+1
  outputLabels : bankNumbers ws fjFooterLabels=n
  outputWidth : bankNumbers ws fjOutWidthCol=graphDfaWidth n
  rowStride : bankNumbers ws fjRowSpanCol=graphDfaRows n
  transitionCount : bankNumbers ws graphTransitionCount=graphDfaCells n
  payloadCount : bankNumbers ws fjPayloadCount=graphDfaBits n
  ordinal : bankNumbers ws fjOutputOrdinal=idx

def GraphPayloadStable (k : Fin 128) : Prop :=
  GraphDecodeStable k ∧ GraphCellStable k ∧ FjBitStable k

instance (k : Fin 128) : Decidable (GraphPayloadStable k) := by unfold GraphPayloadStable; infer_instance

theorem GraphPayloadBank.transport {ws zs : List (Row 128)} {n start idx : ℕ}
    (h : GraphPayloadBank ws n start idx)
    (hk : ∀ k,GraphPayloadStable k → bankNumbers zs k=bankNumbers ws k) :
    GraphPayloadBank zs n start idx :=
  ⟨(hk _ (by decide)).trans h.stateCount,(hk _ (by decide)).trans h.alphabetCount,
   (hk _ (by decide)).trans h.inputWidth,(hk _ (by decide)).trans h.startState,
   (hk _ (by decide)).trans h.zero,(hk _ (by decide)).trans h.one,
   (hk _ (by decide)).trans h.outputStates,(hk _ (by decide)).trans h.outputLabels,
   (hk _ (by decide)).trans h.outputWidth,(hk _ (by decide)).trans h.rowStride,
   (hk _ (by decide)).trans h.transitionCount,(hk _ (by decide)).trans h.payloadCount,
   (hk _ (by decide)).trans h.ordinal⟩

def graphOrdinalBitWriterWith (mode : DfaRecord) (Q : AlignedRoutine) :=
  let P := graphDecodeIndex mode
  let B := graphSelectedBitWriterWith mode Q
  linkWriter P.silentWriter B P.stop (fun _ => B.machine.initial)

def graphOrdinalBitExitWith (mode : DfaRecord) (Q : AlignedRoutine) :
    Fin (virtualControls (graphOrdinalBitWriterWith mode Q).machine)→Bool :=
  secondExit (graphSelectedBitExitWith mode Q)

def graphOrdinalBitWriter (mode : DfaRecord) :=
  graphOrdinalBitWriterWith mode (graphQuery mode)

def graphOrdinalBitExit (mode : DfaRecord) :=
  graphOrdinalBitExitWith mode (graphQuery mode)

theorem graph_payload_bit_from_query {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (start target : Fin n)
    (query : GraphQueryContract Q x mode e target) (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hBank : GraphPayloadBank ws n start.val idx) (hIn : GraphIndexIn mode n idx)
    (hW : graphDfaWidth n<ws.length) (hFit : N<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit pc, WriterCall (graphOrdinalBitWriterWith mode Q) x (graphOrdinalBitExitWith mode Q)
      (b+1+128*ws.length) debit (alignedAt (graphOrdinalBitWriterWith mode Q).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [graphDfaDigit e target idx] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n start.val idx := by
  let f := graphIndexFields mode n idx
  have hn : 0<n := Nat.zero_lt_of_lt start.isLt
  obtain ⟨hp,ha,hj⟩ := graph_index_bounds mode n idx hn hIn
  let p : Fin (n+1) := ⟨f.1,hp⟩
  let a : Fin n := ⟨f.2.1,ha⟩
  obtain ⟨tA,wA,da,hA,hDataA,hLenA,hLA,hRA,hP,hC,hJ,hKeepA⟩ :=
    graph_decode_first mode x 0 b t ws n idx hn hIn hBank.ordinal hBank.zero hBank.one
      hBank.rowStride hBank.outputWidth hBank.transitionCount hL hRows hR
  have hBankA := hBank.transport (fun k hk => hKeepA k hk.1)
  obtain ⟨u,out,db,pc,hB,hDataB,hLenB,hLB,hRB,hKeepB⟩ :=
    graph_selected_bit_from_query mode e Q x target query p a b f.2.2 tA wA
      hBankA.stateCount hBankA.alphabetCount hBankA.inputWidth hP hC hBankA.zero hBankA.one hJ
      (by rw [hLenA]; exact hj.trans hW) (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRB
  obtain ⟨_,hSilent⟩ := hA.silent_call
  have hJoin := WriterCall.link (resume:=fun _ => (graphSelectedBitWriterWith mode Q).machine.initial) 0 hSilent hB
  have hResult : (graphCellResult mode e target p a).testBit f.2.2=graphDfaDigit e target idx := by
    cases mode
    · have he : ¬idx<graphDfaCells n := Nat.not_lt.mpr hIn.1
      simp only [graphCellResult,graphDfaDigit,if_neg he,f,graphIndexFields]
      have hf := graphFinal_eq target p
      change graphFinal target (idx-graphDfaCells n)=final target p at hf
      rw [hf]
      cases final target p <;> decide
    · change idx<graphDfaCells n at hIn
      simp only [graphCellResult,graphDfaDigit,if_pos hIn,graphTransitionBit]
      rw [←graphDest_eq_step e p a]
      rfl
  rw [hResult] at hJoin
  exact ⟨u,out,_,rightPC pc,hJoin,hDataB,hLenB.trans hLenA,hLB,hRB,
    hBankA.transport (fun k hk => hKeepB k hk.2.1 hk.2.2)⟩

theorem graph_payload_bit_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hBank : GraphPayloadBank ws n start.val idx) (hIn : GraphIndexIn mode n idx)
    (hW : graphDfaWidth n<ws.length) (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := listInput (encodeGraph e start target)
    ∃ u out debit pc, WriterCall (graphOrdinalBitWriter mode) x (graphOrdinalBitExit mode)
      (b+1+128*ws.length) debit (alignedAt (graphOrdinalBitWriter mode).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [graphDfaDigit e target idx] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n start.val idx  :=
  graph_payload_bit_from_query mode e (graphQuery mode) (listInput (encodeGraph e start target))
    start target (explicit_graph_query_contract mode e start target) idx b t ws hBank hIn hW hFit hL hRows hR

end P13.Diagnostics.ReachabilityDFA
