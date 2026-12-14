import P13.PhysicalCounting.ImplicitKnownNext

/-! Exact complete single-choice comparison once the source control,
input observation and old bit have selected an instruction.
Selection and iteration over all choices are separate from this
single execution. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def chosenInstructionCompare {q : ℕ} : Instruction q→AlignedRoutine
  | .accept => candidateCompare initZero
  | .reject => candidateCompare fjDivOneCol
  | .next s v di dj => selectedNextCompare s.val v di dj

structure LocalSourceBank {N k : ℕ} (ws : List (Row 128)) (I : Fin (N+2))
    (J : Fin (k+1)) (w : Fin (2^(k+1))) (z : ℕ) : Prop where
  lowZero : value (column (localWordCols 0) ws)=0
  bitAddress : value (column (localWordCols 1) ws)=J.val
  maskSeed : value (column (localWordCols 2) ws)=1
  quotientZero : value (column (localWordCols 5) ws)=0
  lowOne : value (column (localWordCols 6) ws)=1
  wordCopy : column (localWordCols 3) ws=column (localWordCols 7) ws
  word : value (column (localWordCols 7) ws)=w.val
  width : k+1≤ws.length
  headOne : value (column (localHeadCols 0) ws)=1
  inputHead : value (column (localHeadCols 1) ws)=I.val
  inputBound : value (column (localHeadCols 2) ws)=N+2
  workHead : value (column (localHeadCols 3) ws)=J.val
  workBound : value (column (localHeadCols 4) ws)=k+1
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws fjDivOneCol=1
  inputRadix : bankNumbers ws implicitRadixInput=N+2
  workRadix : bankNumbers ws implicitRadixWork=k+1
  tapeRadix : bankNumbers ws implicitRadixTape=2^(k+1)
  target : bankNumbers ws implicitTargetState=z

private theorem rank_tick_chosen_next {q c N k : ℕ} (M : Program q c) (obs : InputSymbol)
    (s s' : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c)
    (v : Bool) (di dj : Direction)
    (h : M.action s obs (w.val.testBit J.val) a=.next s' v di dj) :
    rankTick M obs (activeRank s I J w) a=nextRank s' v di dj I J w := by
  cases he : move di I with
  | none =>
    rw [nextRank,he]
    exact rankTick_overrun M obs s s' I J w a v di dj h (.inl he)
  | some I' =>
    cases hj : move dj J with
    | none =>
      rw [nextRank,he,hj]
      exact rankTick_overrun M obs s s' I J w a v di dj h (.inr hj)
    | some J' =>
      rw [nextRank,he,hj]
      exact rankTick_next M obs s s' I I' J J' w a v di dj h he hj

theorem chosen_instruction_compare_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (s : Fin q)
    (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c) (z : ℕ)
    (hBank : LocalSourceBank ws I J w z)
    (hCount : q≤2^ws.length) (hCard : P11.Complexity.WorkTape.size q N k≤2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let p := activeRank s I J w
    let inst := M.action s (readInput x I) (w.val.testBit J.val) a
    ∃ u out debit, AlignedRun (chosenInstructionCompare inst) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if (packedOrdinalStep M x p a).val=z then 1 else 0) ∧
      ∀ j,selectedNextStable j → bankNumbers out j=bankNumbers ws j := by
  let p := activeRank s I J w
  have hRead : inputAddress (packedCodec q N k p)=I := by rw [activeRank_decode]; rfl
  have hExact : rankTick M (readInput x I) p a=packedOrdinalStep M x p a := by
    simpa only [hRead] using rankTick_exact M x p a
  change ∃ u out debit, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    bankNumbers out fjFinalColumn=(if (packedOrdinalStep M x p a).val=z then 1 else 0) ∧ _
  rw [←hExact]
  cases h : M.action s (readInput x I) (w.val.testBit J.val) a with
  | accept =>
    rw [rankTick_accept M (readInput x I) s I J w a h]
    obtain ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
      candidate_compare_first initZero x i b t ws 0 z hBank.zero hBank.target hBank.zero hBank.one
        hL hRows hR
    exact ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,
      fun j hj => hKeep j hj.2.2.2.2.2.2.2.2⟩
  | reject =>
    rw [rankTick_reject M (readInput x I) s I J w a h]
    obtain ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
      candidate_compare_first fjDivOneCol x i b t ws 1 z hBank.one hBank.target hBank.zero hBank.one
        hL hRows hR
    exact ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,
      fun j hj => hKeep j hj.2.2.2.2.2.2.2.2⟩
  | next s' v di dj =>
    rw [rank_tick_chosen_next M (readInput x I) s s' I J w a v di dj h]
    exact selected_next_compare_first s' v di dj x i b t ws I J w z hBank.lowZero hBank.bitAddress
      hBank.maskSeed hBank.quotientZero hBank.lowOne hBank.wordCopy hBank.word hBank.width hBank.headOne
      hBank.inputHead hBank.inputBound hBank.workHead hBank.workBound hBank.zero hBank.one
      hBank.inputRadix hBank.workRadix hBank.tapeRadix hBank.target (s'.isLt.trans_le hCount) hCard hL hRows hR

end P13.Diagnostics.ReachabilityDFA
