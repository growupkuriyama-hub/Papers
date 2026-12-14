import P13.PhysicalCounting.DiagnosticWidthGate
import P13.PhysicalCounting.DiagnosticPositiveGuardedTest

/-! Run the actual width check after shape and positivity. Restore every
temporary column before entering the original numeric initializer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev BankAccepts {r N : ℕ} (K : Source r 2) (x : Fin N→Bool) (cap : ℕ)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) : Prop :=
  ∃ as, BoundedTrace K x cap (bankAt K.initial i b t) as ∧
    read (TwoTrack.step K x) (bankAt K.initial i b t) as=none

def bankThen {q r : ℕ} (A : Source q 1) (exit : Fin q→Bool) (K : Source r 2) :=
  link (singleChoice A 2) K exit (fun _ => K.initial)

theorem bank_then_exact {q r N cap a b : ℕ} (A : Source q 1) (exit : Fin q→Bool) (K : Source r 2)
    (x : Fin N→Bool) (i : Fin (N+2)) (t u : ℕ→Symbol) (p : Fin q) (as : List (Fin 1))
    (hE : FirstExit A x exit (bankAt A.initial i a t) as (bankAt p i b u))
    (hB : BoundedTrace A x cap (bankAt A.initial i a t) as) :
    BankAccepts (bankThen A exit K) x cap i a t ↔ BankAccepts K x cap i b u := by
  let M := bankThen A exit K
  have h := compiled_deterministic_call_iff A K exit (fun _ => K.initial) x (0 : Fin 2) hE hB
  exact (bounded_compile_from_iff M x cap (bankAt M.initial i a t)).symm.trans h

abbrev retreatThen {r : ℕ} (K : Source r 2) := bankThen (fixedRetreat 1) (advanceExit (C:=1)) K
abbrev advanceThen {r : ℕ} (K : Source r 2) := bankThen (fixedAdvance 1) (advanceExit (C:=1)) K

theorem bank_retreat_then {N r cap : ℕ} (K : Source r 2) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (h : b+1≤cap) :
    BankAccepts (retreatThen K) x cap i (b+1) t ↔ BankAccepts K x cap i b t := by
  obtain ⟨hE,hB⟩ := fixed_retreat_first x i b 1 t (0 : Fin 2) (by decide)
  exact bank_then_exact _ _ K x i t t _ _ hE (hB.mono h)

theorem bank_advance_then {N r cap : ℕ} (K : Source r 2) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (h : b+1≤cap) :
    BankAccepts (advanceThen K) x cap i b t ↔ BankAccepts K x cap i (b+1) t := by
  obtain ⟨hE,hB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  exact bank_then_exact _ _ K x i t t _ _ hE (hB.mono h)

def clearWidthPlan : List BankInstruction :=
  [.copy initZero widthStateArg,.copy initZero widthLo,.copy initZero widthHi,
    .copy initZero widthPower,.copy initZero widthScratch]

theorem clear_width_effect (v : BankNumbers) (hz : v initZero=0) (k : Fin 128) :
    bankPlanEffect clearWidthPlan v k = if WidthTemporary k then 0 else v k := by
  by_cases h₁ : k=widthStateArg
  · subst k; simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,hz]
  by_cases h₂ : k=widthLo
  · subst k; simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,hz]
  by_cases h₃ : k=widthHi
  · subst k; simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,hz]
  by_cases h₄ : k=widthPower
  · subst k; simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,hz]
  by_cases h₅ : k=widthScratch
  · subst k; simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,hz]
  simp (disch := decide) [clearWidthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,WidthTemporary,
    h₁,h₂,h₃,h₄,h₅,Function.update_of_ne h₁,Function.update_of_ne h₂,
    Function.update_of_ne h₃,Function.update_of_ne h₄,Function.update_of_ne h₅]

def clearWidthThen {r : ℕ} (K : Source r 2) :=
  retreatThen (bankThen (bankPlan clearWidthPlan).source (bankPlan clearWidthPlan).exit K)

def positiveWidthThen {r : ℕ} (K : Source r 2) :=
  advanceThen (positiveDimensionsThen initN initM initW initZero productScratch
    (retreatThen (widthThen (clearWidthThen K))))

theorem positive_width_then_frame {N r : ℕ} (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hZero : bankNumbers ws initZero=0)
    (hTemps : ∀ k,WidthTemporary k → bankNumbers ws k=0)
    (hn : 0<bankNumbers ws initN) (hm : 0<bankNumbers ws initM) (hw : 0<bankNumbers ws initW)
    (hState : Length.width (bankNumbers ws initN-1)<ws.length)
    (hPayload : Length.width (bankNumbers ws payloadLenCol)<ws.length) :
    let cap := b+1+128*ws.length
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠productScratch → bankNumbers zs k=bankNumbers ws k) ∧
      (BankAccepts (positiveWidthThen K) x cap i b t ↔
        (Length.width (bankNumbers ws initN-1)≤bankNumbers ws initW ∧
         bankNumbers ws initW≤Length.width (bankNumbers ws payloadLenCol)+1) ∧
        BankAccepts K x cap i b u) := by
  let cap := b+1+128*ws.length
  let B := widthThen (clearWidthThen K)
  let R := retreatThen B
  let A := positiveDimensionsThen initN initM initW initZero productScratch R
  have hCap : b+1≤cap := by dsimp [cap]; omega
  have hA := bank_advance_then A x i b t hCap
  obtain ⟨v,ys,hData,hLen,hL,hR,hKeep,hP⟩ :=
    positive_dimensions_then_iff initN initM initW initZero productScratch
      (by decide) (by decide) (by decide) (by decide) R x i b t ws hZero hl hRows hr
  have valKeep (k : Fin 128) (hk : k≠productScratch) : bankNumbers ys k=bankNumbers ws k := congrArg value (hKeep k hk)
  have hP' : BankAccepts A x cap i (b+1) t ↔ BankAccepts R x cap i (b+1) v := by
    have hp : 0<value (column initN ws) ∧ 0<value (column initM ws) ∧ 0<value (column initW ws) := ⟨hn,hm,hw⟩
    exact hP.trans (and_iff_right hp)
  have hBack := bank_retreat_then B x i b v hCap
  obtain ⟨u,zs,hDataZ,hLenZ,hLZ,hRZ,hKeepZ,hWidth⟩ :=
    checked_width_then_iff (clearWidthThen K) x i b v ys hL hData (by rwa [hLen])
      (by rwa [valKeep initZero (by decide)]) (by rwa [valKeep initN (by decide)])
      (by rwa [hLen,valKeep initN (by decide)]) (by rwa [hLen,valKeep payloadLenCol (by decide)])
  change BankAccepts B x (b+1+128*ys.length) i b v ↔
      (Length.width (bankNumbers ys initN-1)≤bankNumbers ys initW ∧
       bankNumbers ys initW≤Length.width (bankNumbers ys payloadLenCol)+1) ∧
      BankAccepts (clearWidthThen K) x (b+1+128*ys.length) i (b+1) u at hWidth
  rw [hLen,valKeep initN (by decide),valKeep initW (by decide),valKeep payloadLenCol (by decide)] at hWidth
  let W := bankPlan clearWidthPlan
  have hClear := bank_retreat_then (bankThen W.source W.exit K) x i b u hCap
  have hSafe : bankPlanSafe zs.length clearWidthPlan (bankNumbers zs) := by
    simp [clearWidthPlan,bankPlanSafe,BankInstruction.safe]
  obtain ⟨u',zs',es,p,hData',hLen',hL',hR',hNum',hE,hB⟩ :=
    bank_plan_first clearWidthPlan x i b u zs hLZ hDataZ (by rwa [hLenZ]) hSafe
  rw [hLenZ,hLen] at hR' hB
  have hFinish := bank_then_exact W.source W.exit K x i u u' p es hE hB
  have hz : bankNumbers zs initZero=0 :=
    (hKeepZ initZero (by decide)).trans ((valKeep initZero (by decide)).trans hZero)
  have hFinal (k : Fin 128) (hk : k≠productScratch) : bankNumbers zs' k=bankNumbers ws k := by
    rw [hNum',clear_width_effect _ hz]
    by_cases ht : WidthTemporary k
    · rw [if_pos ht,hTemps _ ht]
    · rw [if_neg ht,hKeepZ _ ht,valKeep _ hk]
  exact ⟨u',zs',hData',hLen'.trans (hLenZ.trans hLen),hL',hR',hFinal,
    hA.trans (hP'.trans (hBack.trans (hWidth.trans (and_congr Iff.rfl (hClear.trans hFinish)))))⟩

theorem positive_width_rejects_zero_bank {N r : ℕ} (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hZero : bankNumbers ws initZero=0)
    (hz : bankNumbers ws initN=0 ∨ bankNumbers ws initM=0 ∨ bankNumbers ws initW=0) :
    ¬BankAccepts (positiveWidthThen K) x (b+1+128*ws.length) i b t := by
  let R := retreatThen (widthThen (clearWidthThen K))
  let A := positiveDimensionsThen initN initM initW initZero productScratch R
  have hCap : b+1≤b+1+128*ws.length := by omega
  intro h
  have hA := (bank_advance_then A x i b t hCap).mp h
  obtain ⟨_,_,_,_,_,_,_,hP⟩ := positive_dimensions_then_iff initN initM initW initZero productScratch
    (by decide) (by decide) (by decide) (by decide) R x i b t ws hZero hl hRows hr
  have hp : 0<bankNumbers ws initN ∧ 0<bankNumbers ws initM ∧ 0<bankNumbers ws initW := (hP.mp hA).1
  rcases hz with hz|hz|hz <;> simp [hz] at hp

def widthDiagnosticSuffix := positiveWidthThen diagnosticSuffix
def widthGuardedFooterMachine := blankShapeThen widthDiagnosticSuffix widthDiagnosticSuffix.initial

def blankWidthThen {r : ℕ} (K : Source r 2) :=
  blankShapeThen (positiveWidthThen K) (positiveWidthThen K).initial

theorem guarded_footer_then_frame {r : ℕ} (K : Source r 2) (F : TableFooter)
    (hn : 0<F.states) (hm : 0<F.alphabet) (hw : 0<F.bits)
    (hShape : F.payload.length=F.states*(F.alphabet*F.bits)) :
    let N := (encodeTableFooter F).length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
    ∃ u zs, Rows u 128 zs ∧ zs.length=diagnosticRegisterWidth ell ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      bankNumbers zs=shapeNumbers F.states F.alphabet F.bits N (bankNumbers zs productScratch) ∧
      (Accepts (blankWidthThen K) (footerInput F) (preparedCap N) ↔
        (Length.width (F.states-1)≤F.bits ∧ F.bits≤Length.width F.payload.length+1) ∧
        BankAccepts K (footerInput F) cap i diagnosticOrigin u) := by
  let N := (encodeTableFooter F).length
  let ell := Length.width N
  let cap := 128+128*diagnosticRegisterWidth ell
  let b := diagnosticOrigin
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,hS,hPayload,hTotal,hGate⟩ :=
    compiled_blank_shape_guarded (positiveWidthThen K) (positiveWidthThen K).initial F
  have hZ := hOther initZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRest (k : Fin 128) (hk : WidthTemporary k) : bankNumbers ws k=0 := by
    rcases hk with hk|hk|hk|hk|hk <;> subst k <;>
      exact hOther _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hPayLe : F.payload.length≤N := by
    have h := footer_length F; unfold sepWidth sepAlphabet sepStates at h; change F.payload.length≤(encodeTableFooter F).length; omega
  have hNLe : F.states-1≤N := by
    have h := footer_length F; unfold sepWidth sepAlphabet sepStates at h; change F.states-1≤(encodeTableFooter F).length; omega
  have hNWidth := Length.width_min (hNLe.trans_lt (Length.fits_width N))
  have hPayWidth := Length.width_min (hPayLe.trans_lt (Length.fits_width N))
  have hWide : ell<ws.length := by
    change ws.length=diagnosticRegisterWidth ell at hLen
    rw [hLen]; unfold diagnosticRegisterWidth; omega
  have hCapEq : b+1+128*ws.length=cap := by rw [hLen]; rfl
  obtain ⟨u,zs,hu,zLen,hLu,hRu,hKeep,hPos⟩ :=
    positive_width_then_frame K (footerInput F) i b t ws hL hData (by rwa [hCapEq])
      hZ hRest
      (by change 0<value (column initN ws); rwa [hN])
      (by change 0<value (column initM ws); rwa [hM])
      (by change 0<value (column initW ws); rwa [hW])
      (by change Length.width (value (column initN ws)-1)<ws.length; rw [hN]; exact hNWidth.trans_lt hWide)
      (by change Length.width (value (column payloadLenCol ws))<ws.length; rw [hPayload,←hShape]; exact hPayWidth.trans_lt hWide)
  change BankAccepts (positiveWidthThen K) (footerInput F) (b+1+128*ws.length) i b t ↔
      (Length.width (value (column initN ws)-1)≤value (column initW ws) ∧
       value (column initW ws)≤Length.width (value (column payloadLenCol ws))+1) ∧
      BankAccepts K (footerInput F) (b+1+128*ws.length) i b u at hPos
  rw [hCapEq,hN,hW,hPayload,←hShape] at hPos
  have hOther' : ∀ c,c≠productScratch → c≠totalCol → c≠strideCol → c≠payloadLenCol →
      c≠initN → c≠initM → c≠initW → value (column c zs)=if c.val=0 then N else 0 := by
    intro k hk h1 h2 h3 h4 h5 h6
    exact (hKeep k hk).trans (hOther k hk h1 h2 h3 h4 h5 h6)
  have hNums := shape_registers zs F.states F.alphabet F.bits N
    ((hKeep strideCol (by decide)).trans hS) ((hKeep payloadLenCol (by decide)).trans hPayload)
    ((hKeep initW (by decide)).trans hW) ((hKeep initM (by decide)).trans hM)
    ((hKeep initN (by decide)).trans hN) ((hKeep totalCol (by decide)).trans hTotal) hOther'
  exact ⟨u,zs,hu,zLen.trans hLen,hLu,by rw [hCapEq] at hRu; exact hRu,hNums,
    (accepts_iff_unbounded_within _ _ _).trans (hGate.trans ((and_iff_right hShape).trans hPos))⟩

theorem width_guarded_footer_frame (F : TableFooter)
    (hn : 0<F.states) (hm : 0<F.alphabet) (hw : 0<F.bits)
    (hShape : F.payload.length=F.states*(F.alphabet*F.bits)) :
    let N := (encodeTableFooter F).length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
    ∃ u zs, Rows u 128 zs ∧ zs.length=diagnosticRegisterWidth ell ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      bankNumbers zs=shapeNumbers F.states F.alphabet F.bits N (bankNumbers zs productScratch) ∧
      (Accepts widthGuardedFooterMachine (footerInput F) (preparedCap N) ↔
        (Length.width (F.states-1)≤F.bits ∧ F.bits≤Length.width F.payload.length+1) ∧
        BankAccepts diagnosticSuffix (footerInput F) cap i diagnosticOrigin u)  :=
  guarded_footer_then_frame diagnosticSuffix F hn hm hw hShape

theorem width_guarded_canonical_test (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    Accepts widthGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔ TableCondition d := by
  obtain ⟨u,zs,hData,hLen,hL,hR,hNums,hGate⟩ := width_guarded_footer_frame F hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
  have hPay := Length.width_min (hx.size.trans_lt (Length.fits_width (encodeTableFooter F).length))
  rw [←hv.2.2.2.1] at hPay
  have hW := hv.2.2.2.2.2.trans (Nat.add_le_add_right hPay 1)
  exact hGate.trans ((and_iff_right hv.2.2.2.2).trans
    (diagnostic_suffix_exact d (footerInput F) hx _ u zs hv.1 hv.2.1 hv.2.2.1
      (valid_footer_fits hv) hW (hx.size.trans_lt (Length.fits_width _)) hLen hL hData hR hNums))

theorem width_guarded_rejects_invalid_width (F : TableFooter) (hn : 0<F.states)
    (hm : 0<F.alphabet) (hw : 0<F.bits) (hShape : F.payload.length=F.states*(F.alphabet*F.bits))
    (hBad : ¬(Length.width (F.states-1)≤F.bits ∧ F.bits≤Length.width F.payload.length+1)) :
    ¬Accepts widthGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨_,_,_,_,_,_,_,hGate⟩ := width_guarded_footer_frame F hn hm hw hShape
  exact fun h => hBad (hGate.mp h).1

theorem width_guarded_rejects_bad_length (F : TableFooter)
    (hBad : F.payload.length≠F.states*(F.alphabet*F.bits)) :
    ¬Accepts widthGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hGate⟩ :=
    compiled_blank_shape_guarded widthDiagnosticSuffix widthDiagnosticSuffix.initial F
  exact fun h => hBad (hGate.mp ((accepts_iff_unbounded_within _ _ _).mp h)).1

theorem width_guarded_rejects_zero_dimension (F : TableFooter)
    (hz : F.states=0 ∨ F.alphabet=0 ∨ F.bits=0) :
    ¬Accepts widthGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,_,_,_,hGate⟩ :=
    compiled_blank_shape_guarded widthDiagnosticSuffix widthDiagnosticSuffix.initial F
  let i : Fin ((encodeTableFooter F).length+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  have hZ := hOther initZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz' : bankNumbers ws initN=0 ∨ bankNumbers ws initM=0 ∨ bankNumbers ws initW=0 := by
    change value (column initN ws)=0 ∨ value (column initM ws)=0 ∨ value (column initW ws)=0
    rwa [hN,hM,hW]
  have h := positive_width_rejects_zero_bank diagnosticSuffix (footerInput F) i diagnosticOrigin t ws hL hData
    (by rw [hLen]; exact hR) hZ hz'
  rw [hLen] at h
  exact fun hA => h (hGate.mp ((accepts_iff_unbounded_within _ _ _).mp hA)).2

end P13.Diagnostics.Indexed.PhysicalAdapter
