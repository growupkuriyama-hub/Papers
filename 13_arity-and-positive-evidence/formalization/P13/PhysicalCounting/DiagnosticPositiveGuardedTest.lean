import P13.PhysicalCounting.DiagnosticPositiveDimensions
import P13.PhysicalCounting.DiagnosticGuardedTest

/-! Gating the numeric/counting suffix on all three positive
dimensions. Only the product scratch register is changed. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open TwoTrack.CommandLoop

private def fixedBack : Source 2 1 :=
  ⟨0,fun p _ v _ => .next 1 v .stay (if p=0 then .left else .stay)⟩

private theorem fixed_back_first {N cap : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (hb : b+1≤cap) :
    FirstExit fixedBack x (advanceExit (C:=1)) (advanceAt 0 i (b+1) t) [0] (advanceAt 1 i b t) ∧
      BoundedTrace fixedBack x cap (advanceAt 0 i (b+1) t) [0] := by
  have h : TwoTrack.step fixedBack x (advanceAt 0 i (b+1) t) 0=advanceAt 1 i b t := by
    simp [TwoTrack.step,fixedBack,advanceAt,move,moveNat,Counter.put_same]
  exact ⟨.more rfl (h.symm ▸ .done rfl),.cons hb (h.symm ▸ .nil (show b≤cap by omega))⟩

def backToDiagnostic := link (singleChoice fixedBack 2) diagnosticSuffix (advanceExit (C:=1))
  (fun _ => diagnosticSuffix.initial)

def checkedDimensions := positiveDimensionsThen initN initM initW initZero productScratch backToDiagnostic

def positiveDiagnosticSuffix := link (singleChoice (fixedAdvance 1) 2) checkedDimensions (advanceExit (C:=1))
  (fun _ => checkedDimensions.initial)

def positiveGuardedFooterMachine := blankShapeThen positiveDiagnosticSuffix positiveDiagnosticSuffix.initial

theorem positive_diagnostic_suffix_frame {N cap : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hCap : cap=128+128*ws.length)
    (hl : t diagnosticOrigin=marker) (hRows : Rows t 128 ws) (hr : t cap=marker)
    (hZero : value (column initZero ws)=0) :
    ∃ u zs, Rows u 128 zs ∧ zs.length=ws.length ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      (∀ k,k≠productScratch→column k zs=column k ws) ∧
      ((∃ as, BoundedTrace positiveDiagnosticSuffix x cap
         (bankAt positiveDiagnosticSuffix.initial i diagnosticOrigin t) as ∧
         read (TwoTrack.step positiveDiagnosticSuffix x)
           (bankAt positiveDiagnosticSuffix.initial i diagnosticOrigin t) as=none) ↔
       (0<value (column initN ws) ∧ 0<value (column initM ws) ∧ 0<value (column initW ws)) ∧
         ∃ as, BoundedTrace diagnosticSuffix x cap (bankAt diagnosticSuffix.initial i diagnosticOrigin u) as ∧
           read (TwoTrack.step diagnosticSuffix x) (bankAt diagnosticSuffix.initial i diagnosticOrigin u) as=none) := by
  subst cap
  let cap := 128+128*ws.length
  let b := diagnosticOrigin
  have hCap : b+1≤cap := by dsimp [b,diagnosticOrigin,cap]; omega
  obtain ⟨hAdv,hAdvB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  have hA := compiled_deterministic_call_iff (fixedAdvance 1) checkedDimensions
      (advanceExit (C:=1)) (fun _ => checkedDimensions.initial) x (0 : Fin 2) hAdv
      (hAdvB.mono hCap)
  let p := bankAt positiveDiagnosticSuffix.initial i b t
  have hA' := (bounded_compile_from_iff positiveDiagnosticSuffix x cap p).symm.trans hA
  obtain ⟨u,zs,hU,hLen,hL,hR,hKeep,hC⟩ :=
    positive_dimensions_then_iff initN initM initW initZero productScratch
      (by decide) (by decide) (by decide) (by decide) backToDiagnostic x i b t ws hZero hl hRows hr
  obtain ⟨hBack,hBackB⟩ := fixed_back_first x i b u hCap
  have hB := compiled_deterministic_call_iff fixedBack diagnosticSuffix (advanceExit (C:=1))
    (fun _ => diagnosticSuffix.initial) x (0 : Fin 2) hBack hBackB
  let p' := bankAt backToDiagnostic.initial i (b+1) u
  have hB' := (bounded_compile_from_iff backToDiagnostic x cap p').symm.trans hB
  exact ⟨u,zs,hU,hLen,hL,hR,hKeep,hA'.trans (hC.trans (and_congr Iff.rfl hB'))⟩

theorem positive_guarded_rejects_zero_dimension (F : TableFooter)
    (hz : F.states=0 ∨ F.alphabet=0 ∨ F.bits=0) :
    ¬Accepts positiveGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,_,_,_,hGate⟩ :=
    compiled_blank_shape_guarded positiveDiagnosticSuffix positiveDiagnosticSuffix.initial F
  have hZ := hOther initZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let N := (encodeTableFooter F).length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨u,zs,_,_,_,_,_,hPos⟩ := positive_diagnostic_suffix_frame (cap:=cap) (footerInput F) i t ws
    (by rw [hLen]) hL hData hR (by exact hZ)
  intro h
  have hPos' := (hPos.mp ((hGate.mp ((accepts_iff_unbounded_within _ _ _).mp h)).2)).1
  rw [hN,hM,hW] at hPos'
  rcases hz with hz|hz|hz <;> simp [hz] at hPos'

theorem positive_guarded_rejects_bad_length (F : TableFooter)
    (hBad : F.payload.length≠F.states*(F.alphabet*F.bits)) :
    ¬Accepts positiveGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  obtain ⟨t,ws,_,_,_,_,_,_,_,_,_,_,_,hGate⟩ :=
    compiled_blank_shape_guarded positiveDiagnosticSuffix positiveDiagnosticSuffix.initial F
  exact fun h => hBad (hGate.mp ((accepts_iff_unbounded_within _ _ _).mp h)).1

theorem positive_guarded_canonical_test (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    Accepts positiveGuardedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔ TableCondition d := by
  let N := (encodeTableFooter F).length
  let ell := Length.width N
  let cap := 128+128*diagnosticRegisterWidth ell
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,hS,hPayload,hTotal,hGate⟩ :=
    compiled_blank_shape_guarded positiveDiagnosticSuffix positiveDiagnosticSuffix.initial F
  have hZ := hOther initZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,zs,hu,zLen,hLu,hRu,hKeep,hPos⟩ := positive_diagnostic_suffix_frame (cap:=cap) (footerInput F) i t ws
    (by rw [hLen]) hL hData hR (by exact hZ)
  have hOther' : ∀ c,c≠productScratch → c≠totalCol → c≠strideCol → c≠payloadLenCol →
      c≠initN → c≠initM → c≠initW → value (column c zs)=if c.val=0 then N else 0 := by
    intro p hp h1 h2 h3 h4 h5 h6
    rw [hKeep p hp]
    exact hOther p hp h1 h2 h3 h4 h5 h6
  have valPres (k : Fin 128) (hk : k≠productScratch) : value (column k zs)=value (column k ws) :=
    congrArg value (hKeep k hk)
  have hNums := shape_registers zs F.states F.alphabet F.bits N
    ((valPres strideCol (by decide)).trans hS) ((valPres payloadLenCol (by decide)).trans hPayload)
    ((valPres initW (by decide)).trans hW) ((valPres initM (by decide)).trans hM)
    ((valPres initN (by decide)).trans hN) ((valPres totalCol (by decide)).trans hTotal) hOther'
  have hPayloadFits : F.payload.length≤N := by rw [hv.2.2.2.1]; exact hx.size
  have hWidth := hv.2.2.2.2.2.trans
    (Nat.add_le_add_right (Length.width_min (hPayloadFits.trans_lt (Length.fits_width N))) 1)
  have hSuffix := diagnostic_suffix_exact d (footerInput F) hx i u zs hv.1 hv.2.1 hv.2.2.1
    (valid_footer_fits hv) hWidth (hx.size.trans_lt (Length.fits_width N)) (zLen.trans hLen)
    hLu hu hRu hNums
  have hp : 0<value (column initN ws) ∧ 0<value (column initM ws) ∧ 0<value (column initW ws) := by
    rw [hN,hM,hW]
    exact ⟨hv.1,hv.2.1,hv.2.2.1⟩
  exact (accepts_iff_unbounded_within _ _ _).trans
    (hGate.trans ((and_iff_right hv.2.2.2.1).trans (hPos.trans ((and_iff_right hp).trans hSuffix))))

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
