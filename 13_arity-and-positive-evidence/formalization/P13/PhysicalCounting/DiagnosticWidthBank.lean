import P13.PhysicalCounting.DiagnosticBankPlan
import P13.PhysicalCounting.DiagnosticBitLength

/-! Build the two bounds of the encoded table width using the actual
bit-length program and aligned register phases. All temporary columns
are named explicitly so the caller can restore their initial zeros. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def bitLengthEntrance (L : BitLengthColumns 128) :=
  link (fixedAdvance 1) (drive (bitLengthDriver L)) advanceExit (fun _ => (drive (bitLengthDriver L)).initial)

def bitLengthPhase (L : BitLengthColumns 128) : BankPhase :=
  ⟨_,link (bitLengthEntrance L) (fixedRetreat 1) (secondExit (nodeExit bitLengthStop)) (fun _ => 0),
    secondExit (advanceExit (C:=1))⟩

/-- The exact temporary power and comparison scratch are deliberately
not part of this interface. They are internal to the phase. -/
theorem bit_length_phase_frame (L : BitLengthColumns 128) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hZero : bankNumbers ws L.zero=0)
    (hFit : Length.width (bankNumbers ws L.arg)<ws.length) :
    let A := bitLengthPhase L
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin A.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers zs L.count=Length.width (bankNumbers ws L.arg) ∧
      (∀ k,k≠L.count → k≠L.power → k≠L.scratch → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit A.source x A.exit (bankAt A.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace A.source x (b+1+128*ws.length) (bankAt A.source.initial i b t) as := by
  let cap := b+1+128*ws.length
  let D := bitLengthDriver L
  let f : Fin 2 → Fin (8*Wide.size 128) := fun _ => (drive D).initial
  let g : Fin (2+8*Wide.size 128) → Fin 2 := fun _ => 0
  have hb : b+1≤cap := by dsimp [cap]; omega
  obtain ⟨hMove,hMoveB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  obtain ⟨bs,u,zs,_,hE,hB,hData,hLen,hL,hR,hValue,hKeep⟩ :=
    bit_length_first L x i b t ws hZero hFit hl hRows hr
  have hEnter : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=driveStart D 0 i (b+1) t := rfl
  have hTo := linked_first_exit (fixedAdvance 1) (drive D) advanceExit (nodeExit bitLengthStop) f x
    (0 : Fin 1) hMove (hEnter.symm ▸ hE)
  obtain ⟨hToB,_⟩ := hMove.chain_bounded (fixedAdvance 1) (drive D) advanceExit f x
    (0 : Fin 1) (hMoveB.mono hb) (hEnter.symm ▸ hB)
  obtain ⟨hBack,hBackB⟩ := fixed_retreat_first x i b 1 u (0 : Fin 2) (by decide)
  have hLeave : resumeConfig g (mapConfig rightPC (driveStart D 7 i (b+1) u))=
      bankAt 0 i (b+1) u := rfl
  have hAll := linked_first_exit (bitLengthEntrance L) (fixedRetreat 1) (secondExit (nodeExit bitLengthStop))
    (advanceExit (C:=1)) g x (0 : Fin 1) hTo (hLeave.symm ▸ hBack)
  obtain ⟨hAllB,_⟩ := hTo.chain_bounded (bitLengthEntrance L) (fixedRetreat 1)
    (secondExit (nodeExit bitLengthStop)) g x (0 : Fin 1) hToB (hLeave.symm ▸ hBackB.mono hb)
  exact ⟨u,zs,_,rightPC (Fin.last 1),hData,hLen,hL,hR,hValue,fun k hc hp hs => congrArg value (hKeep k hc hp hs),
    hAll,hAllB⟩

open DiagnosticColumns

abbrev widthStateArg : Fin 128 := 75
abbrev widthLo : Fin 128 := 76
abbrev widthHi : Fin 128 := 77
abbrev widthPower : Fin 128 := 78
abbrev widthScratch : Fin 128 := 79

def stateBitLength : BitLengthColumns 128 :=
  ⟨initZero,widthStateArg,widthLo,widthPower,widthScratch,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def payloadBitLength : BitLengthColumns 128 :=
  ⟨initZero,payloadLenCol,widthHi,widthPower,widthScratch,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def prepareWidthArg : List BankInstruction := [.copy initN widthStateArg,.dec widthStateArg]

def widthBank : BankPhase :=
  (bankPlan prepareWidthArg).thenDo ((bitLengthPhase stateBitLength).thenDo
    ((bitLengthPhase payloadBitLength).thenDo (offsetPhase .add widthHi)))

def WidthTemporary (k : Fin 128) : Prop :=
  k=widthStateArg ∨ k=widthLo ∨ k=widthHi ∨ k=widthPower ∨ k=widthScratch

instance (k : Fin 128) : Decidable (WidthTemporary k) := by unfold WidthTemporary; infer_instance

theorem width_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hZero : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hState : Length.width (bankNumbers ws initN-1)<ws.length)
    (hPayload : Length.width (bankNumbers ws payloadLenCol)<ws.length) :
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin widthBank.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers zs widthLo=Length.width (bankNumbers ws initN-1) ∧
      bankNumbers zs widthHi=Length.width (bankNumbers ws payloadLenCol)+1 ∧
      (∀ k, ¬WidthTemporary k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit widthBank.source x widthBank.exit (bankAt widthBank.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace widthBank.source x (b+1+128*ws.length) (bankAt widthBank.source.initial i b t) as := by
  let A := bankPlan prepareWidthArg
  let B := bitLengthPhase stateBitLength
  let D := bitLengthPhase payloadBitLength
  let E := offsetPhase .add widthHi
  have hSafe : bankPlanSafe ws.length prepareWidthArg (bankNumbers ws) := by
    simp [prepareWidthArg,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,copyNumbers,
      Function.update_of_ne (by decide : initZero≠widthStateArg),hZero,hn]
  obtain ⟨tA,wA,as,pA,hDataA,hLenA,hLA,hRA,hNumsA,hEA,hBA⟩ :=
    bank_plan_first prepareWidthArg x i b t ws hl hRows hr hSafe
  have hKeepA (k : Fin 128) (hk : k≠widthStateArg) : bankNumbers wA k=bankNumbers ws k := by
    simp [hNumsA,prepareWidthArg,bankPlanEffect,BankInstruction.effect,copyNumbers,hk]
  have hArgA : bankNumbers wA widthStateArg=bankNumbers ws initN-1 := by
    simp [hNumsA,prepareWidthArg,bankPlanEffect,BankInstruction.effect,copyNumbers]
  obtain ⟨tB,wB,bs,pB,hDataB,hLenB,hLB,hRB,hLo,hKeepB,hEB,hBB⟩ :=
    bit_length_phase_frame stateBitLength x i b tA wA hLA hDataA (by rwa [hLenA])
      ((hKeepA initZero (by decide)).trans hZero) (by rwa [hLenA,show stateBitLength.arg=widthStateArg from rfl,hArgA])
  change bankNumbers wB widthLo=Length.width (bankNumbers wA widthStateArg) at hLo
  rw [hArgA] at hLo
  have hZeroB := (hKeepB initZero (by decide) (by decide) (by decide)).trans ((hKeepA _ (by decide)).trans hZero)
  have hPayloadB := (hKeepB payloadLenCol (by decide) (by decide) (by decide)).trans (hKeepA _ (by decide))
  obtain ⟨tD,wD,ds,pD,hDataD,hLenD,hLD,hRD,hHi,hKeepD,hED,hBD⟩ :=
    bit_length_phase_frame payloadBitLength x i b tB wB hLB hDataB (by rwa [hLenB])
      hZeroB (by rwa [hLenB,hLenA,show payloadBitLength.arg=payloadLenCol from rfl,hPayloadB])
  change bankNumbers wD widthHi=Length.width (bankNumbers wB payloadLenCol) at hHi
  rw [hPayloadB] at hHi
  have hZeroD := (hKeepD initZero (by decide) (by decide) (by decide)).trans hZeroB
  have hInc : bankNumbers wD widthHi+1<2^wD.length := by
    rw [hHi,hLenD,hLenB,hLenA]
    exact (show Length.width (bankNumbers ws payloadLenCol)+1≤ws.length by omega).trans_lt Nat.lt_two_pow_self
  obtain ⟨tE,wE,es,pE,hDataE,hLenE,hLE,hRE,hNumsE,hEE,hBE⟩ :=
    increment_phase widthHi x i b tD wD hLD hDataD (by rwa [hLenD]) ⟨hZeroD,hInc⟩
  change bankNumbers wE = Function.update (bankNumbers wD) widthHi (bankNumbers wD widthHi+1) at hNumsE
  have hLoE : bankNumbers wE widthLo=Length.width (bankNumbers ws initN-1) := by
    rw [hNumsE,Function.update_of_ne (by decide : widthLo≠widthHi)]
    exact (hKeepD widthLo (by decide) (by decide) (by decide)).trans hLo
  have hHiE : bankNumbers wE widthHi=Length.width (bankNumbers ws payloadLenCol)+1 := by
    rw [hNumsE,Function.update_self,hHi]
  have hKeepE (k : Fin 128) (hk : ¬WidthTemporary k) : bankNumbers wE k=bankNumbers ws k := by
    have h1 : k≠widthStateArg := fun h => hk (.inl h)
    have h2 : k≠widthLo := fun h => hk (.inr (.inl h))
    have h3 : k≠widthHi := fun h => hk (.inr (.inr (.inl h)))
    have h4 : k≠widthPower := fun h => hk (.inr (.inr (.inr (.inl h))))
    have h5 : k≠widthScratch := fun h => hk (.inr (.inr (.inr (.inr h))))
    rw [hNumsE,Function.update_of_ne h3,hKeepD k h3 h4 h5,hKeepB k h2 h4 h5,hKeepA k h1]
  have hDE := linked_first_exit D.source E.source D.exit E.exit (fun _ => E.source.initial) x
    (0 : Fin 1) hED hEE
  obtain ⟨hBDE,_⟩ := hED.chain_bounded D.source E.source D.exit (fun _ => E.source.initial) x
    (0 : Fin 1) hBD (by rwa [←hLenD])
  have hBDE' := linked_first_exit B.source (D.thenDo E).source B.exit (D.thenDo E).exit
    (fun _ => (D.thenDo E).source.initial) x (0 : Fin 1) hEB hDE
  obtain ⟨hBDEB,_⟩ := hEB.chain_bounded B.source (D.thenDo E).source B.exit
    (fun _ => (D.thenDo E).source.initial) x (0 : Fin 1) hBB (by rwa [←hLenB])
  have hAll := linked_first_exit A.source (B.thenDo (D.thenDo E)).source A.exit
    (B.thenDo (D.thenDo E)).exit (fun _ => (B.thenDo (D.thenDo E)).source.initial) x (0 : Fin 1) hEA hBDE'
  obtain ⟨hAllB,_⟩ := hEA.chain_bounded A.source (B.thenDo (D.thenDo E)).source A.exit
    (fun _ => (B.thenDo (D.thenDo E)).source.initial) x (0 : Fin 1) hBA (by rwa [←hLenA])
  exact ⟨tE,wE,_,rightPC (rightPC (rightPC pE)),hDataE,
    hLenE.trans (hLenD.trans (hLenB.trans hLenA)),hLE,by simpa only [hLenD,hLenB,hLenA] using hRE,hLoE,hHiE,hKeepE,hAll,hAllB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
