import P13.PhysicalCounting.ImplicitCandidateCompare
import P13.PhysicalCheckedTick

/-! Check one already selected next instruction. The existing
physical head outcome tag chooses between live successor comparison
and the rejecting ordinal. No target re-interpretation or machine
step is given as an oracle. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def selectedNextResume (s : ℕ) (pc : Fin (WideNextActionSize localWordCols)) :
    Fin (branchRoutine (activeCandidateCompare s) (candidateCompare fjDivOneCol)).control :=
  let a := activeCandidateCompare s
  let d := candidateCompare fjDivOneCol
  let good := wideNextActionGood localWordCols pc
  selectedPC a d good (selectedRoutine a d good).code.initial

def selectedNextCompare (s : ℕ) (v : Bool) (di dj : Direction) : AlignedRoutine :=
  let X := wideNextAction localWordCols localHeadCols v di dj
  let A := branchRoutine (activeCandidateCompare s) (candidateCompare fjDivOneCol)
  ⟨WideNextActionSize localWordCols+A.control,
    link X A.code (wideNextActionExit localWordCols) (selectedNextResume s),secondExit A.stop⟩

def selectedNextStable (j : Fin 128) : Prop :=
  j∉Set.range localWordCols ∧ j≠localHeadCols 1 ∧ j≠localHeadCols 3 ∧ j≠localHeadCols 5 ∧ candidatePreserved j

private theorem noWordOverlap : Disjoint (Set.range localWordCols) (Set.range localHeadCols) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  exact (by decide : ∀ i j,localHeadCols j≠localWordCols i) i j h

private theorem nextReturnPC {N ni nj : ℕ} (di dj : Direction) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (I : Fin ni) (J : Fin nj) :
    ∃ pc, mapConfig (rightPC (q:= (wideWorkPatch localWordCols false).control))
      (wideHeadOutcome localHeadCols di dj i b t I J)=alignedAt pc i (b+1) t := by
  cases hi : move di I with
  | none => rw [wideHeadOutcome,hi]; exact ⟨_,rfl⟩
  | some I' => rw [wideHeadOutcome,hi]; exact ⟨_,rfl⟩

set_option maxHeartbeats 1600000 in
theorem selected_next_compare_first {q N k : ℕ} (s : Fin q) (v : Bool) (di dj : Direction)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1))) (z : ℕ)
    (hZ : value (column (localWordCols 0) ws)=0) (hK : value (column (localWordCols 1) ws)=J.val)
    (hM : value (column (localWordCols 2) ws)=1) (hQ : value (column (localWordCols 5) ws)=0)
    (hOne : value (column (localWordCols 6) ws)=1) (hCopy : column (localWordCols 3) ws=column (localWordCols 7) ws)
    (hWord : value (column (localWordCols 7) ws)=w.val) (hFit : k+1≤ws.length)
    (hhOne : value (column (localHeadCols 0) ws)=1) (hhI : value (column (localHeadCols 1) ws)=I.val)
    (hhNi : value (column (localHeadCols 2) ws)=N+2) (hhJ : value (column (localHeadCols 3) ws)=J.val)
    (hhNj : value (column (localHeadCols 4) ws)=k+1)
    (hZero : bankNumbers ws initZero=0) (hUnit : bankNumbers ws fjDivOneCol=1)
    (hRI : bankNumbers ws implicitRadixInput=N+2) (hRJ : bankNumbers ws implicitRadixWork=k+1)
    (hRW : bankNumbers ws implicitRadixTape=2^(k+1)) (hTgt : bankNumbers ws implicitTargetState=z)
    (hSize : s.val<2^ws.length) (hCard : P11.Complexity.WorkTape.size q N k≤2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (selectedNextCompare s.val v di dj) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if (nextRank s v di dj I J w).val=z then 1 else 0) ∧
      ∀ j,selectedNextStable j → bankNumbers out j=bankNumbers ws j := by
  let A := activeCandidateCompare s.val
  let B := candidateCompare fjDivOneCol
  let X := wideNextAction localWordCols localHeadCols v di dj
  let f := (move di I).isSome && (move dj J).isSome
  let R := (nextRank s v di dj I J w).val
  obtain ⟨tA,a,as,hS,hE,hDataA,hLenA,hLA,hRA,hAct⟩ :=
    wide_next_action_first localWordCols localHeadCols noWordOverlap v di dj x i b t ws I J J w
      hZ hK hM hQ hOne hCopy hWord hFit hhOne hhI hhNi hhJ hhNj hL hRows hR
  obtain ⟨pc,hpc⟩ := nextReturnPC di dj i b tA I J
  rw [hpc] at hE
  have hFlag : wideNextActionGood localWordCols pc=f := by
    have he := wide_next_action_good localWordCols localHeadCols di dj i b tA I J
    rw [hpc] at he
    exact he
  have stay (j : Fin 128) (h₀ : j∉Set.range localWordCols)
      (h₁ : j≠localHeadCols 1) (h₃ : j≠localHeadCols 3) (h₅ : j≠localHeadCols 5) :
      bankNumbers a j=bankNumbers ws j := congrArg value (hAct.frame j h₀ h₁ h₃ h₅)
  have stay' (j : Fin 128) (hj : selectedNextStable j) : bankNumbers a j=bankNumbers ws j :=
    stay j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1
  have hzA := (stay initZero (by decide) (by decide) (by decide) (by decide)).trans hZero
  have huA := (stay fjDivOneCol (by decide) (by decide) (by decide) (by decide)).trans hUnit
  have htA := (stay implicitTargetState (by decide) (by decide) (by decide) (by decide)).trans hTgt
  have hrA : tA (b+1+128*a.length)=marker := by rwa [hLenA]
  have hJob : ∃ u out d, AlignedRun (selectedRoutine A B f) x i (b+1) (b+1+128*a.length) d tA u ∧
      Rows u (b+1) out ∧ out.length=a.length ∧ u b=marker ∧ u (b+1+128*a.length)=marker ∧
      bankNumbers out fjFinalColumn=(if R=z then 1 else 0) ∧
      ∀ j,selectedNextStable j → bankNumbers out j=bankNumbers a j := by
    have reject (hf : f=false) (hr : R=1) : ∃ u out d,
        AlignedRun (selectedRoutine A B f) x i (b+1) (b+1+128*a.length) d tA u ∧
        Rows u (b+1) out ∧ out.length=a.length ∧ u b=marker ∧ u (b+1+128*a.length)=marker ∧
        bankNumbers out fjFinalColumn=(if R=z then 1 else 0) ∧
        ∀ j,selectedNextStable j → bankNumbers out j=bankNumbers a j := by
      obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
        candidate_compare_first fjDivOneCol x i b tA a 1 z huA htA hzA huA hLA hDataA hrA
      rw [hf,hr]
      exact ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,
        fun j hj => hKeep j hj.2.2.2.2.2.2.2.2⟩
    cases he : move di I with
    | none => exact reject (by simp [f,he]) (by simp [R,nextRank,he,rejectingRank])
    | some I' =>
      cases hj : move dj J with
      | none => exact reject (by simp [f,he,hj]) (by simp [R,nextRank,he,hj,rejectingRank])
      | some J' =>
        have hRANK : R=(activeRank s I' J' (packedWrite w J v)).val := by simp [R,nextRank,he,hj]
        have hJ' : bankNumbers a (localHeadCols 3)=J'.val := by
          have hWork := hAct.workHead
          rw [he] at hWork
          exact hWork J' hj
        obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
          active_candidate_compare_first x i b tA a s I' J' (packedWrite w J v) z hzA huA
            hAct.outputWord (hAct.inputHead I' he) hJ'
            ((stay implicitRadixInput (by decide) (by decide) (by decide) (by decide)).trans hRI)
            ((stay implicitRadixWork (by decide) (by decide) (by decide) (by decide)).trans hRJ)
            ((stay implicitRadixTape (by decide) (by decide) (by decide) (by decide)).trans hRW) htA
            (by rwa [hLenA]) (by rw [hLenA]; exact (activeRank s I' J' (packedWrite w J v)).isLt.trans_le hCard)
            hLA hDataA hrA
        rw [show f=true by simp [f,he,hj],hRANK]
        exact ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,fun j h => hKeep j h.2.2.2.2⟩
  obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,hKeep⟩ := hJob
  obtain ⟨pB,bs,hTime,hS',hE'⟩ := hB.trace
  obtain ⟨hBS,hBE⟩ := branch_replay A B f x hS' hE'
  have hMid : resumeConfig (selectedNextResume s.val) (alignedAt pc i (b+1) tA)=
      mapConfig (selectedPC A B f) (alignedAt (selectedRoutine A B f).code.initial i (b+1) tA) := by
    change alignedAt (selectedNextResume s.val pc) i (b+1) tA=_
    rw [selectedNextResume,hFlag]
    rfl
  rw [hLenA] at hBS hRight
  have hAllE := linked_first_exit X (branchRoutine A B).code (wideNextActionExit localWordCols)
    (branchRoutine A B).stop (selectedNextResume s.val) x (0 : Fin 1) hE (hMid.symm ▸ hBE)
  obtain ⟨hAllS,_⟩ := hE.chain_bounded X (branchRoutine A B).code (wideNextActionExit localWordCols)
    (selectedNextResume s.val) x (0 : Fin 1) hS (hMid.symm ▸ hBS)
  exact ⟨u,out,_,⟨⟨rightPC (selectedPC A B f pB),as++0::bs,le_rfl,hAllS,hAllE⟩⟩,
    hData,hLen.trans hLenA,hLeft,hRight,hVal,fun j hj => (hKeep j hj).trans (stay' j hj)⟩

end P13.Diagnostics.ReachabilityDFA
