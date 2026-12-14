import P13.PhysicalCounting.FleischerJackWidthAtLeastOne

/-! The prepared source physically computes its canonical cell width.
It must use max(1, bitlength(n-1)), not the target validator's wider
interval of acceptable representations. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def sourceWidthFloorEntrance := link (fixedAdvance 1) sourceWidthFloorAtRow.code
  (advanceExit (C:=1)) (fun _ => sourceWidthFloorAtRow.code.initial)

def sourceWidthFloorBank : BankPhase :=
  ⟨_,link sourceWidthFloorEntrance (fixedRetreat 1) (secondExit sourceWidthFloorAtRow.stop) (fun _ => 0),
    secondExit (advanceExit (C:=1))⟩

theorem source_width_floor_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hone : bankNumbers ws sourceFlagUnit=1) :
    let cap := b+1+128*ws.length
    let A := sourceWidthFloorBank
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin A.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs widthLo=max 1 (bankNumbers ws widthLo) ∧
      (∀ k,k≠widthLo → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit A.source x A.exit (bankAt A.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace A.source x cap (bankAt A.source.initial i b t) as := by
  let cap := b+1+128*ws.length
  let D := sourceWidthFloorAtRow
  let f : Fin 2→Fin D.control := fun _ => D.code.initial
  let g : Fin (2+D.control)→Fin 2 := fun _ => 0
  have hb : b+1≤cap := by dsimp [cap]; omega
  obtain ⟨hMove,hMoveB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  obtain ⟨u,zs,hRun,hData,hLen,hVal,hKeep,hLeft,hRight⟩ :=
    source_width_floor_at_row_first x i b t ws hl hRows hr hz hone
  obtain ⟨p,as,_,hB,hE⟩ := hRun.trace
  have hEnter : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=
      alignedAt D.code.initial i (b+1) t := rfl
  have hTo := linked_first_exit (fixedAdvance 1) D.code advanceExit D.stop f x
    (0 : Fin 1) hMove (hEnter.symm ▸ hE)
  obtain ⟨hToB,_⟩ := hMove.chain_bounded (fixedAdvance 1) D.code advanceExit f x
    (0 : Fin 1) (hMoveB.mono hb) (hEnter.symm ▸ hB)
  obtain ⟨hBack,hBackB⟩ := fixed_retreat_first x i b 1 u (0 : Fin 2) (by decide)
  have hLeave : resumeConfig g (mapConfig rightPC (alignedAt p i (b+1) u))=
      bankAt 0 i (b+1) u := rfl
  have hAll := linked_first_exit sourceWidthFloorEntrance (fixedRetreat 1) (secondExit D.stop)
    (advanceExit (C:=1)) g x (0 : Fin 1) hTo (hLeave.symm ▸ hBack)
  obtain ⟨hAllB,_⟩ := hTo.chain_bounded sourceWidthFloorEntrance (fixedRetreat 1)
    (secondExit D.stop) g x (0 : Fin 1) hToB (hLeave.symm ▸ hBackB.mono hb)
  exact ⟨u,zs,_,rightPC (Fin.last 1),hData,hLen,hLeft,hRight,hVal,
    fun k hk => congrArg value (hKeep k hk),hAll,hAllB⟩

def sourceWidthArgPlan : List BankInstruction :=
  [.copy initZero sourceFlagUnit,.inc sourceFlagUnit,
    .copy initN widthStateArg,.dec widthStateArg]

def sourceCanonicalWidth :=
  (bankPlan sourceWidthArgPlan).thenDo
    ((bitLengthPhase stateBitLength).thenDo sourceWidthFloorBank)

def SourceWidthTemp (k : Fin 128) : Prop :=
  k=sourceFlagUnit ∨ k=widthStateArg ∨ k=widthLo ∨ k=widthPower ∨ k=widthScratch

theorem source_width_arg_safe (W : ℕ) (v : BankNumbers) (hz : v initZero=0)
    (hn : 0<v initN) (hW : 0<W) : bankPlanSafe W sourceWidthArgPlan v := by
  simp (disch := decide) [sourceWidthArgPlan,bankPlanSafe,BankInstruction.safe,
    BankInstruction.effect,copyNumbers,hz,hn,Nat.ne_of_gt hW]

set_option maxHeartbeats 700000 in
theorem source_canonical_width_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hFit : Length.width (bankNumbers ws initN-1)<ws.length) :
    let cap := b+1+128*ws.length
    let A := sourceCanonicalWidth
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin A.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs widthLo=tableBitWidth (bankNumbers ws initN) ∧
      (∀ k,¬SourceWidthTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit A.source x A.exit (bankAt A.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace A.source x cap (bankAt A.source.initial i b t) as := by
  let A := bankPlan sourceWidthArgPlan
  let B := bitLengthPhase stateBitLength
  let F := sourceWidthFloorBank
  obtain ⟨u,us,as,p,hA,hLenA,hLA,hRA,hNumA,hEA,hBA⟩ :=
    bank_plan_first sourceWidthArgPlan x i b t ws hl hRows hr (source_width_arg_safe _ _ hz hn (by omega))
  have hKeepA (k : Fin 128) (h1 : k≠sourceFlagUnit) (h2 : k≠widthStateArg) :
      bankNumbers us k=bankNumbers ws k := by
    simp [hNumA,sourceWidthArgPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,
      Function.update_of_ne h1,Function.update_of_ne h2]
  have hArg : bankNumbers us widthStateArg=bankNumbers ws initN-1 := by
    simp (disch := decide) [hNumA,sourceWidthArgPlan,bankPlanEffect,BankInstruction.effect,copyNumbers]
  have hOneA : bankNumbers us sourceFlagUnit=1 := by
    simp (disch := decide) [hNumA,sourceWidthArgPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,hz]
  have hZeroA := (hKeepA initZero (by decide) (by decide)).trans hz
  obtain ⟨v,vs,bs,q,hB,hLenB,hLB,hRB,hVal,hKeepB,hEB,hBB⟩ :=
    bit_length_phase_frame stateBitLength x i b u us hLA hA (by rwa [hLenA])
      hZeroA (by rwa [show stateBitLength.arg=widthStateArg from rfl,hArg,hLenA])
  change bankNumbers vs widthLo=Length.width (bankNumbers us widthStateArg) at hVal
  rw [hArg] at hVal
  have hZeroB := (hKeepB initZero (by decide) (by decide) (by decide)).trans hZeroA
  have hOneB := (hKeepB sourceFlagUnit (by decide) (by decide) (by decide)).trans hOneA
  obtain ⟨z,zs,cs,r,hF,hLenF,hLF,hRF,hWidth,hKeepF,hEF,hBF⟩ :=
    source_width_floor_bank_first x i b v vs hLB hB (by rw [hLenB]; exact hRB) hZeroB hOneB
  rw [hVal] at hWidth
  let g : Fin B.controls→Fin F.controls := fun _ => F.source.initial
  have hGo : resumeConfig g (bankAt q i b v)=bankAt F.source.initial i b v := rfl
  rw [hLenA] at hBB
  rw [hLenB,hLenA] at hRF hBF
  have hEBF := linked_first_exit B.source F.source B.exit F.exit g x (0 : Fin 1) hEB (hGo.symm ▸ hEF)
  obtain ⟨hBBF,_⟩ := hEB.chain_bounded B.source F.source B.exit g x (0 : Fin 1) hBB (hGo.symm ▸ hBF)
  change FirstExit (B.thenDo F).source x (B.thenDo F).exit
    (bankAt (B.thenDo F).source.initial i b u) (bs++0::cs) (bankAt (rightPC r) i b z) at hEBF
  change BoundedTrace (B.thenDo F).source x (b+1+128*ws.length)
    (bankAt (B.thenDo F).source.initial i b u) (bs++0::cs) at hBBF
  let f : Fin A.controls→Fin (B.thenDo F).controls := fun _ => (B.thenDo F).source.initial
  have hGo' : resumeConfig f (bankAt p i b u)=bankAt (B.thenDo F).source.initial i b u := rfl
  have hAll := linked_first_exit A.source (B.thenDo F).source A.exit (B.thenDo F).exit
    f x (0 : Fin 1) hEA (hGo'.symm ▸ hEBF)
  obtain ⟨hAllB,_⟩ := hEA.chain_bounded A.source (B.thenDo F).source A.exit f x
    (0 : Fin 1) hBA (hGo'.symm ▸ hBBF)
  refine ⟨z,zs,as++0::(bs++0::cs),rightPC (rightPC r),hF,hLenF.trans (hLenB.trans hLenA),
    hLF,hRF,hWidth,?_,hAll,hAllB⟩
  intro k hk
  simp only [SourceWidthTemp,not_or] at hk
  exact (hKeepF k hk.2.2.1).trans ((hKeepB k hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2).trans (hKeepA k hk.1 hk.2.1))

end P13.Diagnostics.Indexed.PhysicalAdapter
