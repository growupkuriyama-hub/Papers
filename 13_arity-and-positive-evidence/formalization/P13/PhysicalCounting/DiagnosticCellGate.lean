import P13.PhysicalCounting.DiagnosticCellSweep

/-! Physically initialize the sweep counter from the dimensions, enter
the payload, and allow an arbitrary continuation only after the
whole scan succeeds. The working columns are cleared on success. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value rewindInput rewindExit rewindConfig)
open TwoTrack.CommandLoop
open DiagnosticColumns

def sweepPlacement (k : Fin 4) : Fin 128 := ![initZero,widthStateArg,widthLo,widthHi] k

def sweepSelection : Fin 4↪Fin 128 := ⟨sweepPlacement,by decide⟩

private theorem sweep_selection_outside (k : Fin 128) (h0 : k≠initZero)
    (h1 : k≠widthStateArg) (h2 : k≠widthLo) (h3 : k≠widthHi) : k∉Set.range sweepSelection := by
  rintro ⟨j,hj⟩
  fin_cases j
  exacts [h0 hj.symm,h1 hj.symm,h2 hj.symm,h3 hj.symm]

def footerSweepLayout : SweepLayout 128 :=
  ⟨sweepSelection,widthPower,initN,initW,
    sweep_selection_outside _ (by decide) (by decide) (by decide) (by decide),
    sweep_selection_outside _ (by decide) (by decide) (by decide) (by decide),
    sweep_selection_outside _ (by decide) (by decide) (by decide) (by decide),
    by decide,by decide⟩

def startPayload : Source 2 1 :=
  ⟨0,fun p _ v _ => if p=0 then .next 1 v .right .stay else .next p v .stay .stay⟩

theorem payload_start_first {N cap : ℕ} (x : Fin N→Bool) (b : ℕ) (t : ℕ→Symbol) (hb : b≤cap) :
    FirstExit startPayload x (advanceExit (C:=1)) (bankAt 0 0 b t) [0] (bankAt 1 1 b t) ∧
    BoundedTrace startPayload x cap (bankAt 0 0 b t) [0] := by
  have hMove : move .right (0 : Fin (N+2))=some 1 := by
    simp [move,Fin.zero_eta,show 0<N+1 by omega]
  have h : TwoTrack.step startPayload x (bankAt 0 0 b t) 0=bankAt 1 1 b t := by
    simp [TwoTrack.step,startPayload,bankAt,hMove,moveNat,Counter.put_same]
  exact ⟨.more rfl (h.symm ▸ .done rfl),.cons hb (h.symm ▸ .nil hb)⟩

theorem bank_then_move_exact {q r N cap a b : ℕ} (A : Source q 1) (exit : Fin q→Bool) (K : Source r 2)
    (x : Fin N→Bool) (i j : Fin (N+2)) (t u : ℕ→Symbol) (p : Fin q) (as : List (Fin 1))
    (he : FirstExit A x exit (bankAt A.initial i a t) as (bankAt p j b u))
    (hB : BoundedTrace A x cap (bankAt A.initial i a t) as) :
    BankAccepts (bankThen A exit K) x cap i a t ↔ BankAccepts K x cap j b u := by
  let M := bankThen A exit K
  exact (bounded_compile_from_iff M x cap (bankAt M.initial i a t)).symm.trans
    (compiled_deterministic_call_iff A K exit (fun _ => K.initial) x (0 : Fin 2) he hB)

def seedSweepPlan : List BankInstruction := [.mulAdd initN initM widthPower]

def guardedSweepCall {r : ℕ} (K : Source r 2) :=
  link (singleChoice (drive (sweepDriver footerSweepLayout)) 2) (pad (Nat.le_succ r) K)
    (nodeExit sweepStop) (guardPC sweepFlag (fun _ => K.initial))

def sweepFooterThen {r : ℕ} (K : Source r 2) :=
  bankThen (bankPlan seedSweepPlan).source (bankPlan seedSweepPlan).exit
    (bankThen rewindInput rewindExit (bankThen startPayload (advanceExit (C:=1))
      (advanceThen (guardedSweepCall (clearWidthThen K)))))

theorem sweep_footer_then_frame {N r : ℕ} (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (n m w : ℕ)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hZ : bankNumbers ws initZero=0)
    (hTemps : ∀ k,WidthTemporary k → bankNumbers ws k=0)
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m) (hW : bankNumbers ws initW=w)
    (hPayload : (n*m)*w≤N) (hCount : n*m<2^ws.length) (hFit : w<ws.length) :
    let cap := b+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (i' : Fin (N+2)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠productScratch → bankNumbers zs k=bankNumbers ws k) ∧
      (CellsFrom x n w 0 (n*m) → i'.val=(n*m)*w+1) ∧
      (BankAccepts (sweepFooterThen K) x cap i b t ↔
        CellsFrom x n w 0 (n*m) ∧ BankAccepts K x cap i' b u) := by
  let cap := b+1+128*ws.length
  let A := bankPlan seedSweepPlan
  let C := clearWidthThen K
  let S := guardedSweepCall C
  let U := advanceThen S
  let P := bankThen startPayload (advanceExit (C:=1)) U
  let R := bankThen rewindInput rewindExit P
  have hb : b+1≤cap := by dsimp [cap]; omega
  have hb' : b≤cap := (Nat.le_succ _).trans hb
  have hzPow := hTemps widthPower (.inr (.inr (.inr (.inl rfl))))
  have hSafe : bankPlanSafe ws.length seedSweepPlan (bankNumbers ws) := by
    simp (disch := decide) [seedSweepPlan,bankPlanSafe,BankInstruction.safe,hZ,hN,hM,hzPow,hCount]
    decide
  obtain ⟨tA,wsA,as,pA,hDataA,hLenA,hLA,hRA,hNums,hEA,hBA⟩ :=
    bank_plan_first seedSweepPlan x i b t ws hL hRows hR hSafe
  have hCountA : bankNumbers wsA widthPower=n*m := by
    simp (disch := decide) [hNums,seedSweepPlan,bankPlanEffect,BankInstruction.effect,productNumbers,hN,hM,hzPow]
  have hKeepA (k : Fin 128) (hp : k≠productScratch) (hw : k≠widthPower) :
      bankNumbers wsA k=bankNumbers ws k := by
    simp [hNums,seedSweepPlan,bankPlanEffect,BankInstruction.effect,productNumbers,
      Function.update_of_ne hp,Function.update_of_ne hw]
  have hEnter := bank_then_exact A.source A.exit R x i t tA pA as hEA hBA
  have hRewind := bank_then_move_exact rewindInput rewindExit P x i 0 tA tA 1 _
    (Counter.rewind_first_exit x i b tA)
    (rewind_bound x (rewindConfig 0 i b tA) hb' (List.replicate (i.val+1) 0))
  obtain ⟨hP,hPB⟩ := payload_start_first x b tA hb'
  have hStart := bank_then_move_exact startPayload (advanceExit (C:=1)) U x 0 1 tA tA 1 _ hP hPB
  have hAdv := bank_advance_then S x 1 b tA hb
  have hPos : (1 : Fin (N+2)).val=0*w+1 := by simp
  have hBound : (0+n*m)*w≤N := by simpa only [Nat.zero_add] using hPayload
  obtain ⟨bs,tB,wsB,j,pB,_,hEB,hBB,hOK,hJ,hDataB,hLenB,hLB,hRB,hZeroB,hKeepB⟩ :=
    physical_cell_sweep_first footerSweepLayout x 0 (n*m) n w 1 b tA wsA hPos hBound
      ((hKeepA initZero (by decide) (by decide)).trans hZ) hCountA
      ((hKeepA initN (by decide) (by decide)).trans hN) ((hKeepA initW (by decide) (by decide)).trans hW)
      (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hBB hRB
  have hGuard := compiled_guarded_call_iff (drive (sweepDriver footerSweepLayout)) C (nodeExit sweepStop)
    sweepFlag (fun _ => C.initial) x hEB hBB
  have hBounded := (bounded_compile_from_iff S x cap (bankAt S.initial 1 (b+1) tA)).symm.trans hGuard
  have hScan : BankAccepts S x cap 1 (b+1) tA ↔ CellsFrom x n w 0 (n*m) ∧ BankAccepts C x cap j (b+1) tB := by
    simpa only [hOK,bankAt] using hBounded
  let B := bankPlan clearWidthPlan
  have hBack := bank_retreat_then (bankThen B.source B.exit K) x j b tB hb
  have hCleanupSafe : bankPlanSafe wsB.length clearWidthPlan (bankNumbers wsB) := by
    simp [clearWidthPlan,bankPlanSafe,BankInstruction.safe]
  obtain ⟨u,zs,cs,p,hData,hLen,hL',hR',hNums',hE,hB⟩ :=
    bank_plan_first clearWidthPlan x j b tB wsB hLB hDataB (by rwa [hLenB,hLenA]) hCleanupSafe
  rw [hLenB,hLenA] at hR' hB
  have hCleanup := bank_then_exact B.source B.exit K x j tB u p cs hE hB
  have hZB : bankNumbers wsB initZero=0 :=
    (congrArg value hZeroB).trans ((hKeepA initZero (by decide) (by decide)).trans hZ)
  have hKeep (k : Fin 128) (hp : k≠productScratch) : bankNumbers zs k=bankNumbers ws k := by
    rw [hNums',clear_width_effect _ hZB]
    by_cases ht : WidthTemporary k
    · rw [if_pos ht,hTemps _ ht]
    have h1 : k≠widthStateArg := fun h => ht (.inl h)
    have h2 : k≠widthLo := fun h => ht (.inr (.inl h))
    have h3 : k≠widthHi := fun h => ht (.inr (.inr (.inl h)))
    have h4 : k≠widthPower := fun h => ht (.inr (.inr (.inr (.inl h))))
    rw [if_neg ht]
    by_cases hk : k=initZero
    · subst k; exact hZB.trans hZ.symm
    · exact (congrArg value (hKeepB k h4 (sweep_selection_outside _ hk h1 h2 h3))).trans (hKeepA _ hp h4)
  exact ⟨u,zs,j,hData,hLen.trans (hLenB.trans hLenA),hL',hR',hKeep,
    (fun h => by simpa only [Nat.zero_add] using hJ (hOK.mpr h)),
    hEnter.trans (hRewind.trans (hStart.trans (hAdv.trans (hScan.trans (and_congr Iff.rfl (hBack.trans hCleanup))))))⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
