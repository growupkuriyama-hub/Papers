import P13.PhysicalCounting.ImplicitGraphGuards

/-! Deterministic existential choice by serial execution. The list
of routines is finite control, not the input. A true result stops
the scan immediately without running any later job. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def fixedChoiceScan : List AlignedRoutine→AlignedRoutine
  | [] => constantGraphQuery false
  | q::rest => q.thenCall (conditionalCall initZero graphBitGuard .skip (fixedChoiceScan rest))

def FixedChoicePost {N : ℕ} (Q : AlignedRoutine) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (P : List (Row 128)→Prop) (f : Bool) : Prop :=
  ∃ u out debit, AlignedRun Q x i (b+1) (b+1+128*ws.length) debit t u ∧
    Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
    bankNumbers out fjFinalColumn=(if f then 1 else 0) ∧ P out

theorem fixed_choice_scan_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (jobs : List (AlignedRoutine×Bool)) (P : List (Row 128)→Prop)
    (hZero : ∀ ws,P ws → bankNumbers ws initZero=0)
    (hConst : ∀ ws out,P ws → (∀ j,j≠fjFinalColumn→bankNumbers out j=bankNumbers ws j) → P out)
    (hJob : ∀ j∈jobs,∀ t ws,P ws → t b=marker→Rows t (b+1) ws→t (b+1+128*ws.length)=marker →
      FixedChoicePost j.1 x i b t ws P j.2)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hP : P ws)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (fixedChoiceScan (jobs.map Prod.fst)) x i b t ws P (jobs.any Prod.snd) := by
  induction jobs generalizing t ws with
  | nil =>
    let c : List (Fin 128×Fin 128) := [(initZero,fjFinalColumn)]
    obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero c x i b t ws hL hRows hR
    refine ⟨u,runCopies c ws,_,hRun,hData,runCopies_length _ _,hLeft,hRight,?_,hConst _ _ hP ?_⟩
    · change bankNumbers (runCopies c ws) fjFinalColumn=0
      rw [bankNumbers,runCopies_column]
      exact hZero _ hP
    · intro j hj
      simp [bankNumbers,runCopies_column,copyOrigin,c,hj]
  | cons j js ih =>
    obtain ⟨tA,a,da,hA,hDataA,hLenA,hLA,hRA,hValA,hPA⟩ := hJob j (.head _) t ws hP hL hRows hR
    let R := fixedChoiceScan (js.map Prod.fst)
    let g := graphBitGuard.all (registerTest a)
    have hZeroA := hZero a hPA
    have hSel : g=j.2 := by
      have h : ∀ k,value (column k a)=bankNumbers a k := fun _ => rfl
      cases he : j.2 <;> simp [g,graphBitGuard,registerTest,h,he,hZeroA,hValA]
    have hRight : tA (b+1+128*a.length)=marker := by rwa [hLenA]
    cases he : j.2 with
    | true =>
      have hSkip : AlignedRun (selectedRoutine .skip R g) x i (b+1) (b+1+128*a.length) 0 tA tA := by
        rw [hSel,he]
        exact aligned_skip _ _ _ _ (by omega) _
      have hTail := conditional_call_same_tape initZero graphBitGuard .skip R
        x i b tA tA a hLA hDataA hRight hSkip
      rw [hLenA] at hTail
      exact ⟨tA,a,_,hA.then hTail,hDataA,hLenA,hLA,hRA,(by simpa only [List.any_cons,he,Bool.true_or] using hValA),hPA⟩
    | false =>
      obtain ⟨u,out,db,hB,hData,hLen,hLeft,hRightB,hVal,hPo⟩ :=
        ih (fun q hq => hJob q (.tail _ hq)) tA a hPA hLA hDataA hRight
      have hSelect : AlignedRun (selectedRoutine .skip R g) x i (b+1) (b+1+128*a.length) db tA u := by
        rw [hSel,he]
        exact hB
      have hTail := conditional_call_same_tape initZero graphBitGuard .skip R x i b tA u a
        hLA hDataA hRight hSelect
      rw [hLenA] at hTail hRightB
      exact ⟨u,out,_,hA.then hTail,hData,hLen.trans hLenA,hLeft,hRightB,
        by simpa only [List.any_cons,he,Bool.false_or] using hVal,hPo⟩

end P13.Diagnostics.ReachabilityDFA
