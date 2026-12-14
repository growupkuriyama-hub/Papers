import P13.PhysicalCounting.ReachabilityGraphCell
import P13.PhysicalCounting.FleischerJackPayloadBit
import P13.PhysicalAlignedSubtract

/-! Decode the running ordinal of the graph-to-DFA payload.
Each arm, transition bits or final flags, uses only a fixed bank. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def GraphIndexIn (mode : DfaRecord) (n idx : ℕ) : Prop :=
  match mode with
  | .transition => idx<graphDfaCells n
  | .finalFlag => graphDfaCells n ≤ idx ∧ idx<graphDfaBits n

def graphIndexFields (mode : DfaRecord) (n idx : ℕ) : ℕ×ℕ×ℕ :=
  match mode with
  | .transition => (idx/graphDfaRows n,(idx%graphDfaRows n)/graphDfaWidth n,(idx%graphDfaRows n)%graphDfaWidth n)
  | .finalFlag => (idx-graphDfaCells n,0,0)

theorem graph_index_bounds (mode : DfaRecord) (n idx : ℕ) (hn : 0<n)
    (h : GraphIndexIn mode n idx) :
    let f := graphIndexFields mode n idx
    f.1<n+1 ∧ f.2.1<n ∧ f.2.2<graphDfaWidth n := by
  have hw : 0<graphDfaWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hs : 0<graphDfaRows n := Nat.mul_pos hn hw
  cases mode with
  | finalFlag =>
    change graphDfaCells n ≤ idx ∧ idx<graphDfaBits n at h
    refine ⟨?_,hn,hw⟩
    change idx-graphDfaCells n<n+1
    unfold graphDfaBits at h
    omega
  | transition =>
    refine ⟨(Nat.div_lt_iff_lt_mul hs).mpr h,(Nat.div_lt_iff_lt_mul hw).mpr (Nat.mod_lt _ hs),Nat.mod_lt _ hw⟩

def graphMoveDecoded := copyRoutine initZero [(fjOutRowCol,fjReadState),(fjOutLabelCol,fjReadLetter)]
def graphPrepFinal := copyRoutine initZero
  [(fjOutputOrdinal,fjReadState),(initZero,fjReadLetter),(initZero,fjBitRemainderCol)]
def graphDecodeIndex : DfaRecord→AlignedRoutine
  | .transition => fjPayloadPrep.thenCall (fjPayloadDecode.thenCall graphMoveDecoded)
  | .finalFlag => graphPrepFinal.thenCall (alignedSubtract graphTransitionCount fjReadState)

def GraphDecodeStable (k : Fin 128) : Prop :=
  k≠fjBitRemainderCol ∧ k≠fjOutRowCol ∧ k≠fjOutLabelCol ∧ k≠fjDivScratchCol ∧
  k≠fjReadState ∧ k≠fjReadLetter

instance (k : Fin 128) : Decidable (GraphDecodeStable k) := by unfold GraphDecodeStable; infer_instance

set_option maxHeartbeats 2000000 in
/-- A single symbolic frame for both ordinal decoders. -/
theorem graph_decode_first {N : ℕ} (mode : DfaRecord) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n idx : ℕ)
    (hn : 0<n) (hIdx : GraphIndexIn mode n idx)
    (hOrd : bankNumbers ws fjOutputOrdinal=idx)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hRow : bankNumbers ws fjRowSpanCol=graphDfaRows n)
    (hWidth : bankNumbers ws fjOutWidthCol=graphDfaWidth n)
    (hCount : bankNumbers ws graphTransitionCount=graphDfaCells n)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let f := graphIndexFields mode n idx
    ∃ u out debit, AlignedRun (graphDecodeIndex mode) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjReadState=f.1 ∧ bankNumbers out fjReadLetter=f.2.1 ∧
      bankNumbers out fjBitRemainderCol=f.2.2 ∧
      ∀ k,GraphDecodeStable k → bankNumbers out k=bankNumbers ws k := by
  cases mode with
  | finalFlag =>
    let copies : List (Fin 128×Fin 128) :=
      [(fjOutputOrdinal,fjReadState),(initZero,fjReadLetter),(initZero,fjBitRemainderCol)]
    obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero copies x i b t ws hL hRows hR
    let wA := runCopies copies ws
    have hlA : wA.length=ws.length := runCopies_length _ _
    have cp (r s : Fin 128) (he : copyOrigin copies r=s) : bankNumbers wA r=bankNumbers ws s :=
      congrArg value ((runCopies_column copies ws r).trans (congrArg (fun z => column z ws) he))
    have hP : bankNumbers wA fjReadState=idx := (cp _ _ (by decide)).trans hOrd
    have hT : bankNumbers wA graphTransitionCount=graphDfaCells n := (cp _ _ (by decide)).trans hCount
    have hLe : value (column graphTransitionCount wA)≤value (column fjReadState wA) := by
      change bankNumbers wA graphTransitionCount≤bankNumbers wA fjReadState
      rw [hT,hP]
      exact hIdx.1
    obtain ⟨u,out,hB,hDataB,hLenB,hBVal,hKeepB,hLB,hRB⟩ :=
      aligned_subtract_first graphTransitionCount fjReadState x i b tA wA hLe hLA hDataA (by rwa [hlA])
    rw [hlA] at hB hRB
    change bankNumbers out fjReadState=bankNumbers wA fjReadState-bankNumbers wA graphTransitionCount at hBVal
    rw [hP,hT] at hBVal
    refine ⟨u,out,_,hA.then hB,hDataB,hLenB.trans hlA,hLB,hRB,hBVal,?_,?_,?_⟩
    · exact (congrArg value (hKeepB _ (by decide))).trans ((cp _ _ (by decide)).trans h0)
    · exact (congrArg value (hKeepB _ (by decide))).trans ((cp _ _ (by decide)).trans h0)
    · intro k hk
      refine (congrArg value (hKeepB _ hk.2.2.2.2.1)).trans (cp _ _ ?_)
      simp [copyOrigin,copies,hk.1,hk.2.2.2.2.1,hk.2.2.2.2.2]
  | transition =>
    obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero fjPayloadCopies x i b t ws hL hRows hR
    let wA := runCopies fjPayloadCopies ws
    let v := bankNumbers wA
    have hlA : wA.length=ws.length := runCopies_length _ _
    have cp (r s : Fin 128) (he : copyOrigin fjPayloadCopies r=s) : bankNumbers wA r=bankNumbers ws s :=
      congrArg value ((runCopies_column fjPayloadCopies ws r).trans (congrArg (fun z => column z ws) he))
    have hSpan : v fjRowSpanCol=graphDfaRows n := (cp _ _ (by decide)).trans hRow
    have hWid : v fjOutWidthCol=graphDfaWidth n := (cp _ _ (by decide)).trans hWidth
    have hOrd' : v fjBitRemainderCol=idx := (cp _ _ (by decide)).trans hOrd
    have hDiv1 : v fjDivOneCol=1 := (cp _ _ (by decide)).trans h1
    have hP : v fjOutRowCol=0 := (cp _ _ (by decide)).trans h0
    have hA0 : v fjOutLabelCol=0 := (cp _ _ (by decide)).trans h0
    have hw : 0<graphDfaWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
    have hd : 0<graphDfaRows n := Nat.mul_pos hn hw
    have hSafe := fj_payload_plan_safe wA.length v (hSpan.symm ▸ hd) (hWid.symm ▸ hw)
      hDiv1 hP hA0 (column_value_fits fjBitRemainderCol wA)
    obtain ⟨tB,wB,hB,hDataB,hLenB,hNs,hLB,hRB⟩ :=
      physical_division_schedule fjDivScratchCol fjPayloadDivisions v (fjPayloadDecoded v)
        hSafe x i b tA wA rfl (fun _ _ => rfl) hLA hDataA (by rwa [hlA])
    obtain ⟨hA',hB',hC'⟩ := fj_payload_decoded_exact v hP hA0
    simp only [hOrd',hSpan,hWid] at hA' hB' hC'
    let copies : List (Fin 128×Fin 128) := [(fjOutRowCol,fjReadState),(fjOutLabelCol,fjReadLetter)]
    obtain ⟨u,hC,hDataC,hLC,hRC⟩ := copy_routine_first initZero copies x i b tB wB hLB hDataB (by rwa [hLenB])
    let out := runCopies copies wB
    have hlB : wB.length=ws.length := hLenB.trans hlA
    rw [hlA] at hB
    rw [hlB] at hC hRC
    have cp' (r s : Fin 128) (he : copyOrigin copies r=s) : bankNumbers out r=bankNumbers wB s :=
      congrArg value ((runCopies_column copies wB r).trans (congrArg (fun z => column z wB) he))
    refine ⟨u,out,_,hA.then (hB.then hC),hDataC,(runCopies_length _ _).trans hlB,hLC,hRC,?_,?_,?_,?_⟩
    · exact (cp' _ _ (by decide)).trans ((hNs _ (by decide)).trans hA')
    · exact (cp' _ _ (by decide)).trans ((hNs _ (by decide)).trans hB')
    · exact (cp' _ _ (by decide)).trans ((hNs _ (by decide)).trans hC')
    · intro k hk
      have hcp1 : copyOrigin fjPayloadCopies k=k := by simp [copyOrigin,fjPayloadCopies,hk.1,hk.2.1,hk.2.2.1]
      have hcp2 : copyOrigin copies k=k := by simp [copyOrigin,copies,hk.2.2.2.2.1,hk.2.2.2.2.2]
      exact (cp' _ _ hcp2).trans ((hNs k hk.2.2.2.1).trans
        ((fj_payload_decoded_frame v k hk.1 hk.2.1 hk.2.2.1).trans (cp _ _ hcp1)))

end P13.Diagnostics.ReachabilityDFA
