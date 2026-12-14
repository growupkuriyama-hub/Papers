import P13.PhysicalCounting.DiagnosticCellGate

/-! Full physical validation on an arbitrary delimited encoding.
No cell-range or DensePrefix promise is used by the verifier. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def scanDiagnosticSuffix := sweepFooterThen diagnosticSuffix
def validatedFooterMachine := blankWidthThen scanDiagnosticSuffix

private theorem temps_shape_zero (n m w input scratch : ℕ) (k : Fin 128) (h : WidthTemporary k) :
    shapeNumbers n m w input scratch k=0 := by
  rcases h with h|h|h|h|h <;> subst k <;> rfl

private theorem shapeNums_except (ws zs : List (Row 128)) (n m w input : ℕ)
    (hNum : bankNumbers ws=shapeNumbers n m w input (bankNumbers ws productScratch))
    (hKeep : ∀ k,k≠productScratch → bankNumbers zs k=bankNumbers ws k) :
    bankNumbers zs=shapeNumbers n m w input (bankNumbers zs productScratch) := by
  funext k
  by_cases hk : k=productScratch
  · subst k; rfl
  rw [hKeep k hk,hNum]
  have hv : k.val≠72 := fun h => hk (Fin.ext h)
  have hBoth : ∀ a b, shapeNumbers n m w input a k=shapeNumbers n m w input b k := by
    intro a b
    unfold shapeNumbers
    split <;> try rfl
    contradiction
  exact hBoth _ _

theorem validated_footer_exact_valid_header (F : TableFooter) (hv : ValidFooter F) :
    let N := (encodeTableFooter F).length
    Accepts validatedFooterMachine (footerInput F) (preparedCap N) ↔
      ∃ d : Fin F.states→Fin F.alphabet→Fin F.states,
        DensePrefix (footerInput F) F.bits d ∧ TableCondition d := by
  let N := (encodeTableFooter F).length
  let ell := Length.width N
  let b := diagnosticOrigin
  let cap := 128+128*diagnosticRegisterWidth ell
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨t,ws,hData,hLen,hL,hR,hNums,hGate⟩ :=
    guarded_footer_then_frame scanDiagnosticSuffix F hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
  have hz : bankNumbers ws initZero=0 := by rw [hNums]; rfl
  have hTs (k : Fin 128) (hk : WidthTemporary k) : bankNumbers ws k=0 :=
    hNums ▸ temps_shape_zero _ _ _ _ _ _ hk
  have hN : bankNumbers ws initN=F.states := by rw [hNums]; rfl
  have hM : bankNumbers ws initM=F.alphabet := by rw [hNums]; rfl
  have hW : bankNumbers ws initW=F.bits := by rw [hNums]; rfl
  have hPay : F.payload.length≤N := by
    have h := footer_length F
    unfold sepWidth sepAlphabet sepStates at h
    change F.payload.length≤(encodeTableFooter F).length
    omega
  have hPayMul : F.states*(F.alphabet*F.bits)≤N := hv.2.2.2.1 ▸ hPay
  have hBitWidth := hv.2.2.2.2.2.trans
    (Nat.add_le_add_right (Length.width_min (hPay.trans_lt (Length.fits_width N))) 1)
  have hLen' : ws.length=diagnosticRegisterWidth ell := hLen
  have hWide : ell+1<ws.length := by rw [hLen']; unfold diagnosticRegisterWidth; omega
  have hRoom : (F.states*F.alphabet)*F.bits≤N := by rwa [Nat.mul_assoc]
  have hCount : F.states*F.alphabet<2^ws.length :=
    (Nat.le_mul_of_pos_right _ hv.2.2.1).trans_lt
      (hRoom.trans_lt ((Length.fits_width N).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  have hEnd : b+1+128*ws.length=cap := by rw [hLen']; rfl
  obtain ⟨u,zs,j,hU,hLenZ,hLU,hRU,hKeep,_,hScan⟩ :=
    sweep_footer_then_frame diagnosticSuffix (footerInput F) i b t ws F.states F.alphabet F.bits
      hL hData (by rwa [hEnd]) hz hTs hN hM hW hRoom hCount (hBitWidth.trans_lt hWide)
  rw [hEnd,←footer_cells_from_iff F hv.2.1] at hScan
  have hCert := hGate.trans ((and_iff_right hv.2.2.2.2).trans hScan)
  have hNumsZ := shapeNums_except ws zs _ _ _ _ hNums hKeep
  have finish (d : Fin F.states→Fin F.alphabet→Fin F.states) (hd : DensePrefix (footerInput F) F.bits d) :
      BankAccepts diagnosticSuffix (footerInput F) cap j b u ↔ TableCondition d :=
    diagnostic_suffix_exact d (footerInput F) hd j u zs hv.1 hv.2.1 hv.2.2.1 (valid_footer_fits hv)
      hBitWidth (hPayMul.trans_lt (Length.fits_width N)) (hLenZ.trans hLen)
      hLU hU (by rw [hEnd] at hRU; exact hRU) hNumsZ
  exact hCert.trans ⟨fun ⟨hc,hEnd'⟩ =>
      let d := decodedCells F hc
      let hd := decoded_cells_prefix F hv hc
      ⟨d,hd,(finish d hd).mp hEnd'⟩,fun ⟨d,hd,hT⟩ =>
    ⟨(footer_cells_in_range_iff F hv).mpr ⟨d,hd⟩,(finish d hd).mpr hT⟩⟩

theorem validated_footer_accepts_implies_header (F : TableFooter) :
    Accepts validatedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) → ValidFooter F := by
  intro h
  let K := scanDiagnosticSuffix
  let M := positiveWidthThen K
  let N := (encodeTableFooter F).length
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨t,ws,hLen,hData,hL,hR,hOther,hN,hM,hW,_,_,_,hGate⟩ :=
    compiled_blank_shape_guarded M M.initial F
  obtain ⟨hShape,hGo⟩ := hGate.mp ((accepts_iff_unbounded_within _ _ _).mp h)
  have hZero := hOther initZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have noZero : ¬(F.states=0 ∨ F.alphabet=0 ∨ F.bits=0) := by
    intro hz
    have hz' : bankNumbers ws initN=0 ∨ bankNumbers ws initM=0 ∨ bankNumbers ws initW=0 := by
      change value (column initN ws)=0 ∨ value (column initM ws)=0 ∨ value (column initW ws)=0
      rwa [hN,hM,hW]
    have hNo := positive_width_rejects_zero_bank K (footerInput F) i diagnosticOrigin t ws hL hData
      (by rw [hLen]; exact hR) hZero hz'
    rw [hLen] at hNo
    exact hNo hGo
  have hn : 0<F.states := Nat.pos_of_ne_zero (fun h0 => noZero (.inl h0))
  have hm : 0<F.alphabet := Nat.pos_of_ne_zero (fun h0 => noZero (.inr (.inl h0)))
  have hw : 0<F.bits := Nat.pos_of_ne_zero (fun h0 => noZero (.inr (.inr h0)))
  obtain ⟨_,_,_,_,_,_,_,hWidth⟩ := guarded_footer_then_frame K F hn hm hw hShape
  exact ⟨hn,hm,hw,hShape,(hWidth.mp h).1⟩

theorem validated_footer_exact (F : TableFooter) :
    let N := (encodeTableFooter F).length
    Accepts validatedFooterMachine (footerInput F) (preparedCap N) ↔
      ValidFooter F ∧ ∃ d : Fin F.states→Fin F.alphabet→Fin F.states,
        DensePrefix (footerInput F) F.bits d ∧ TableCondition d := by
  constructor
  · intro h
    have hv := validated_footer_accepts_implies_header F h
    exact ⟨hv,(validated_footer_exact_valid_header F hv).mp h⟩
  · rintro ⟨hv,h⟩
    exact (validated_footer_exact_valid_header F hv).mpr h

theorem validated_footer_rejects_bad_cell (F : TableFooter) (hBad : ¬FooterCellsInRange F) :
    ¬Accepts validatedFooterMachine (footerInput F) (preparedCap (encodeTableFooter F).length) := by
  intro h
  obtain ⟨hv,d,hx,_⟩ := (validated_footer_exact F).mp h
  exact hBad ((footer_cells_in_range_iff F hv).mpr ⟨d,hx⟩)

end P13.Diagnostics.Indexed.PhysicalAdapter
