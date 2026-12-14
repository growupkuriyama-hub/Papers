import P13.PhysicalCounting.DiagnosticGuardedShape
import P13.PhysicalCounting.DiagnosticBlankTest

/-! The shape bit now gates the actual numeric initializer and
counting program, not just a test continuation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value rewindConfig rewindExit rewindInput)
open TwoTrack.CommandLoop

private def numericPlan := bankPlan prepareBankPlan

def numericRewind := link numericPlan.source rewindInput numericPlan.exit (fun _ => 0)
def numericReady := link numericRewind (fixedAdvance 1) (secondExit rewindExit) (fun _ => 0)
def numericReadyExit : Fin (numericPlan.controls+2+2)→Bool := secondExit (advanceExit (C:=1))

def diagnosticSuffix := link (singleChoice numericReady 2) fixedProgram numericReadyExit
  (fun _ => fixedProgram.initial)

def guardedFooterMachine := blankShapeThen diagnosticSuffix diagnosticSuffix.initial

theorem numeric_ready_first {N n m w ell : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (t : ℕ→Symbol) (ws : List (Row 128)) (hn : 0<n) (hm : 0<m) (hw : 0<w)
    (hFit : n*(m*w)<2^ell) (hLen : ws.length=diagnosticRegisterWidth ell)
    (hL : t diagnosticOrigin=marker) (hData : Rows t 128 ws)
    (hR : t (128+128*diagnosticRegisterWidth ell)=marker)
    (hNums : bankNumbers ws=shapeNumbers n m w N (bankNumbers ws productScratch)) :
    let cap := 128+128*diagnosticRegisterWidth ell
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)),
      zs.length=diagnosticRegisterWidth ell ∧ Rows u 128 zs ∧
      u diagnosticOrigin=marker ∧ u cap=marker ∧ initialValues n m w zs ∧
      FirstExit numericReady x numericReadyExit (bankAt numericReady.initial i diagnosticOrigin t)
        as (mapConfig rightPC (advanceAt (Fin.last 1) 0 128 u)) ∧
      BoundedTrace numericReady x cap (bankAt numericReady.initial i diagnosticOrigin t) as := by
  let cap := 128+128*diagnosticRegisterWidth ell
  let b := diagnosticOrigin
  let f : Fin numericPlan.controls→Fin 2 := fun _ => 0
  let g : Fin (numericPlan.controls+2)→Fin 2 := fun _ => 0
  have hV := (diagnostic_numeric_capacity hn hm hw hFit).1
  obtain ⟨u,zs,as,p,hRows,hN,hLeft,hRight,hVals,hE,hBound⟩ :=
    prepared_bank_first x i b t ws n m w N (bankNumbers ws productScratch) hn hm (by rwa [hLen])
      hL hData (by rwa [hLen]) hNums
  rw [hLen] at hBound hRight
  have hB : b≤cap := by dsimp [b,cap,diagnosticOrigin]; omega
  have hRewind := Counter.rewind_first_exit x i b u
  have hRewindB := rewind_bound x (rewindConfig 0 i b u) hB (List.replicate (i.val+1) (0 : Fin 1))
  have hEntry : resumeConfig f (bankAt p i b u)=rewindConfig 0 i b u := rfl
  have hRW := linked_first_exit numericPlan.source rewindInput numericPlan.exit rewindExit f x
    (0 : Fin 1) hE (hEntry.symm ▸ hRewind)
  obtain ⟨hRWB,_⟩ := hE.chain_bounded numericPlan.source rewindInput numericPlan.exit f x
    (0 : Fin 1) hBound (hEntry.symm ▸ hRewindB)
  obtain ⟨hA,hAB⟩ := fixed_advance_replay (C:=1) x 0 b 1 u 0 (by decide)
  have hMove : resumeConfig g (mapConfig rightPC (rewindConfig 1 (n:=N) 0 b u))=
      advanceAt (C:=1) 0 0 b u := rfl
  have hFinal := linked_first_exit numericRewind (fixedAdvance 1) (secondExit rewindExit) advanceExit g x
    (0 : Fin 1) hRW (hMove.symm ▸ hA)
  obtain ⟨hFinalB,_⟩ := hRW.chain_bounded numericRewind (fixedAdvance 1) (secondExit rewindExit) g x
    (0 : Fin 1) hRWB (hMove.symm ▸ hAB.mono (show 128≤cap by simp [cap]))
  exact ⟨u,zs,_,hN.trans hLen,hRows,hLeft,hRight,hVals,hFinal,hFinalB⟩

theorem diagnostic_suffix_exact {N n m w ell : ℕ} (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d) (i : Fin (N+2))
    (t : ℕ→Symbol) (ws : List (Row 128)) (hn : 0<n) (hm : 0<m) (hw : 0<w)
    (hState : n≤2^w) (hWidth : w≤ell+1)
    (hFit : n*(m*w)<2^ell) (hLen : ws.length=diagnosticRegisterWidth ell)
    (hL : t diagnosticOrigin=marker) (hData : Rows t 128 ws)
    (hR : t (128+128*diagnosticRegisterWidth ell)=marker)
    (hNums : bankNumbers ws=shapeNumbers n m w N (bankNumbers ws productScratch)) :
    let cap := 128+128*diagnosticRegisterWidth ell
    let p := bankAt diagnosticSuffix.initial i diagnosticOrigin t
    (∃ as, BoundedTrace diagnosticSuffix x cap p as ∧
      read (TwoTrack.step diagnosticSuffix x) p as=none) ↔ TableCondition d := by
  let cap := 128+128*diagnosticRegisterWidth ell
  let p := bankAt diagnosticSuffix.initial i diagnosticOrigin t
  obtain ⟨u,zs,as,hN,hData',hL',hR',hVals,hE,hBound⟩ :=
    numeric_ready_first x i t ws hn hm hw hFit hLen hL hData hR hNums
  have hCall := compiled_deterministic_call_iff numericReady fixedProgram numericReadyExit
    (fun _ => fixedProgram.initial) x (0 : Fin 2) hE hBound
  let start := mapConfig (pc (0 : Fin 13)) (countingLayerAt (n:=N) layerLayout 0 diagnosticOrigin u)
  have hPrep := fixed_prepared_test_on d x hx hn hm hw hState hWidth hFit diagnosticOrigin u zs
    hN hVals hL' hData' hR'
  have hEntry := (bounded_compile_from_iff fixedProgram x cap start).symm.trans hPrep
  exact (bounded_compile_from_iff diagnosticSuffix x cap p).symm.trans (hCall.trans hEntry)

theorem guarded_footer_rejects_bad_length (F : TableFooter)
    (hBad : F.payload.length≠F.states*(F.alphabet*F.bits)) :
    ¬ Accepts guardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨t,ws,_,_,_,_,_,_,_,_,_,_,_,he⟩ :=
    compiled_blank_shape_guarded diagnosticSuffix diagnosticSuffix.initial F
  exact fun h => hBad (he.mp ((accepts_iff_unbounded_within _ _ _).mp h)).1

theorem guarded_footer_canonical_test (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    Accepts guardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔ TableCondition d := by
  let N := (encodeTableFooter F).length
  let ell := Length.width N
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,hS,hPayload,hTotal,he⟩ :=
    compiled_blank_shape_guarded diagnosticSuffix diagnosticSuffix.initial F
  have hNums := shape_registers ws F.states F.alphabet F.bits N hS hPayload hW hM hN hTotal hOther
  have hPayloadFits : F.payload.length≤N := by rw [hv.2.2.2.1]; exact hx.size
  have hWidth := hv.2.2.2.2.2.trans
    (Nat.add_le_add_right (Length.width_min (hPayloadFits.trans_lt (Length.fits_width N))) 1)
  have hSuffix := diagnostic_suffix_exact d (footerInput F) hx i t ws hv.1 hv.2.1 hv.2.2.1
    (valid_footer_fits hv) hWidth (hx.size.trans_lt (Length.fits_width N)) hLen hL hData hR hNums
  exact (accepts_iff_unbounded_within _ _ _).trans (he.trans ((and_iff_right hv.2.2.2.1).trans hSuffix))

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
