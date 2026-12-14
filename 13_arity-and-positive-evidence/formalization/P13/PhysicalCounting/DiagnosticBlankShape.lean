import P13.PhysicalCounting.DiagnosticShapeCheck

/-! Blank-start shape validation. A validly delimited footer can
still announce the wrong dimensions. The fixed machine rejects that
length equality even when the announced dimensions do not fit the
payload, without overflowing its arithmetic bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

theorem footer_arithmetic_fits (d : TableFooter) (extra pad : ℕ) (he : 0<extra) (hp : 2≤pad) :
    let n := (encodeTableFooter d).length
    let ell := Length.width n
    let width := ell+extra+ell*pad
    d.alphabet*d.bits<2^width ∧ d.states*(d.alphabet*d.bits)<2^width ∧
      d.states*(d.alphabet*d.bits)+(d.states+d.alphabet+d.bits+3)<2^width := by
  dsimp only
  let n := (encodeTableFooter d).length
  let ell := Length.width n
  let width := ell+extra+ell*pad
  have hN := footer_length d
  unfold sepWidth sepAlphabet sepStates at hN
  have hPos : 0<n := by dsimp [n]; omega
  have fit : n<2^ell := Length.fits_width n
  have hC : n^3<2^(ell*3) := by simpa only [pow_mul] using Nat.pow_lt_pow_left fit (by decide : 3≠0)
  have h1 : n<2^(ell*3) :=
    fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : d.alphabet*d.bits≤n*n := Nat.mul_le_mul (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hE : d.states*(d.alphabet*d.bits)≤n^3 := by
    have h := Nat.mul_le_mul (show d.states≤n by dsimp [n]; omega) hD
    simpa only [pow_succ,pow_zero,Nat.one_mul,Nat.mul_assoc] using h
  have hF : d.alphabet*d.bits≤n^3 :=
    hD.trans (by
      have h := Nat.le_mul_of_pos_right (n*n) hPos
      simpa only [pow_succ,pow_zero,Nat.one_mul] using h)
  have hOver : d.states+d.alphabet+d.bits+3≤n := by dsimp [n]; omega
  have hW : ell*3+1≤width := by
    have h := Nat.mul_le_mul_left ell hp
    dsimp [width]
    omega
  have hTarget : 2^(ell*3+1)≤2^width := Nat.pow_le_pow_right (by decide) hW
  have hTotal : d.states*(d.alphabet*d.bits)+(d.states+d.alphabet+d.bits+3)<2^(ell*3+1) := by
    rw [pow_succ]
    omega
  have hScale : 2^(ell*3)≤2^width := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hF.trans_lt (hC.trans_le hScale),hE.trans_lt (hC.trans_le hScale),hTotal.trans_le hTarget⟩

def productsControl := ((2+Wide.size 128)+((2+3*Wide.size 128)+2))+
  ((2+Wide.size 128)+((2+3*Wide.size 128)+2))
abbrev BlankFooterControl (extra pad : ℕ) := BlankWorkspaceControl extra pad+
    ((FooterRoundControls 128+FooterRoundControls 128)+FooterRoundControls 128)

def blankShapeProducts (extra pad : ℕ) := link (blankReadFooter extra pad) footerProducts
  (blankFooterExit extra pad) (fun _ => footerProducts.initial)

def blankShapeCheck (extra pad : ℕ) := link (blankShapeProducts extra pad) shapeCheck
  (secondExit footerProductsExit) (fun _ => shapeCheck.initial)

def blankShapeExit (extra pad : ℕ) :
    Fin ((BlankFooterControl extra pad+productsControl)+
      (((2+(shapeCopies.length+1)*Wide.size 128)+(shapeTerms.length+1)*Wide.size 128)+Wide.size 128))→Bool :=
  secondExit shapeExit

abbrev BankNumbers := Fin 128 → ℕ

def bankNumbers (ws : List (Row 128)) : BankNumbers := fun k => value (column k ws)

def shapeNumbers (n m w input scratch : ℕ) : BankNumbers := fun k => match k.val with
  | 0 => input
  | 49 => w
  | 50 => m
  | 51 => m*w
  | 53 => n
  | 72 => scratch
  | 73 => n*(m*w)
  | 74 => n*(m*w)+(n+m+w+3)
  | _ => 0

set_option maxHeartbeats 1100000 in
theorem blank_shape_first (d : TableFooter) (extra pad : ℕ) (hExtra : 0<extra) (hPad : 2≤pad) :
    let n := (encodeTableFooter d).length
    let ell := Length.width n
    let width := ell+extra+ell*pad
    let e : Fin (n+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
    let cap := 128+128*width
    let x := footerInput d
    ∃ (bad : Bool) (u : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)),
      (bad=false ↔ d.payload.length=d.states*(d.alphabet*d.bits)) ∧
      ws.length=width ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      value (column strideCol ws)=d.alphabet*d.bits ∧ value (column payloadLenCol ws)=d.states*(d.alphabet*d.bits) ∧
      value (column initW ws)=d.bits ∧ value (column initM ws)=d.alphabet ∧ value (column initN ws)=d.states ∧
      (∀ c,c≠productScratch → c≠totalCol → c≠strideCol → c≠payloadLenCol →
        c≠initN → c≠initM → c≠initW → value (column c ws)=if c.val=0 then n else 0) ∧
      value (column totalCol ws)=d.states*(d.alphabet*d.bits)+(d.states+d.alphabet+d.bits+3) ∧
      FirstExit (blankShapeCheck extra pad) x (blankShapeExit extra pad) (initial (blankShapeCheck extra pad))
        as (mapConfig rightPC (mapConfig rightPC (Wide.active (Wide.done bad) e diagnosticOrigin u))) ∧
      BoundedTrace (blankShapeCheck extra pad) x cap (initial (blankShapeCheck extra pad)) as := by
  let n := (encodeTableFooter d).length
  let ell := Length.width n
  let width := ell+extra+ell*pad
  let e : Fin (n+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
  let cap := 128+128*width
  let x := footerInput d
  let b := diagnosticOrigin
  let M := blankReadFooter extra pad
  let f := fun (_ : Fin (BlankFooterControl extra pad)) => footerProducts.initial
  let g := fun (_ : Fin (BlankFooterControl extra pad+productsControl)) => shapeCheck.initial
  obtain ⟨fitS,fitP,fitA⟩ := footer_arithmetic_fits d extra pad hExtra hPad
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hW,hM,hN,hOther,hE,hB⟩ := blank_footer_fields_first d extra pad hExtra
  have hZero : value (column initZero ws)=0 := hOther _ (by decide) (by decide) (by decide)
  have hStride : value (column strideCol ws)=0 := hOther _ (by decide) (by decide) (by decide)
  have hPay : value (column payloadLenCol ws)=0 := hOther _ (by decide) (by decide) (by decide)
  have hLenVal : value (column 0 ws)=n := hOther _ (by decide) (by decide) (by decide)
  obtain ⟨t₁,ws₁,bs,hPE,hPB,hR₁,hLen₁,hL₁,hLast₁,hS,hPay₁,hKeep₁⟩ :=
    footer_products_first x e b t ws hL hRows (by rwa [hLen]) hZero hStride hPay
      (by rwa [hM,hW,hLen]) (by rwa [hN,hM,hW,hLen])
  rw [hLen] at hPB hLast₁
  rw [hM,hW] at hS
  rw [hN,hM,hW] at hPay₁
  have hTail : ws₁.length=width := hLen₁.trans hLen
  have hStart : resumeConfig f (mapConfig rightPC (mapConfig rightPC (mapConfig leftPC (bankAt 3 e b t))))=
      bankAt footerProducts.initial e b t := rfl
  have hP := linked_first_exit M footerProducts (blankFooterExit extra pad) footerProductsExit f x (0 : Fin 1)
    hE (hStart.symm ▸ hPE)
  obtain ⟨hPS,_⟩ := hE.chain_bounded M footerProducts (blankFooterExit extra pad) f x (0 : Fin 1)
    hB (hStart.symm ▸ hPB)
  have hZ₁ : value (column initZero ws₁)=0 := (congrArg value (hKeep₁ initZero (by decide) (by decide) (by decide))).trans hZero
  have hpW : column initW ws₁=column initW ws := hKeep₁ initW (by decide) (by decide) (by decide)
  have hpM : column initM ws₁=column initM ws := hKeep₁ initM (by decide) (by decide) (by decide)
  have hpN : column initN ws₁=column initN ws := hKeep₁ initN (by decide) (by decide) (by decide)
  have hp0 : column (0 : Fin 128) ws₁=column 0 ws := hKeep₁ 0 (by decide) (by decide) (by decide)
  obtain ⟨bad,u,out,cs,hFlag,hTotal,hCE,hCB,hOut,hLen₂,hLeft,hRight,hKeep₂⟩ :=
    shape_check_first x e b t₁ ws₁ hL₁ hR₁ (by rwa [hTail]) hZ₁
      (by rwa [hTail,hPay₁,hpN,hpM,hpW,hN,hM,hW])
  rw [hTail] at hCB hRight
  rw [hPay₁,hpN,hpM,hpW,hp0,hN,hM,hW,hLenVal] at hFlag
  have hShape : bad=false ↔ d.payload.length=d.states*(d.alphabet*d.bits) := by
    rw [hFlag]
    change (encodeTableFooter d).length = d.states*(d.alphabet*d.bits)+(d.states+d.alphabet+d.bits+3) ↔ _
    rw [footer_length]
    unfold sepWidth sepAlphabet sepStates
    omega
  have hEntry : resumeConfig g (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (bankAt 1 e b t₁))))=
      bankAt shapeCheck.initial e b t₁ := rfl
  have hAll := linked_first_exit (blankShapeProducts extra pad) shapeCheck (secondExit footerProductsExit)
    shapeExit g x (0 : Fin 1) hP (hEntry.symm ▸ hCE)
  obtain ⟨hAllB,_⟩ := hP.chain_bounded (blankShapeProducts extra pad) shapeCheck (secondExit footerProductsExit)
    g x (0 : Fin 1) hPS (hEntry.symm ▸ hCB)
  refine ⟨bad,u,out, (as++0::bs)++0::cs,hShape,hLen₂.trans hTail,hOut,hLeft,hRight,?_,?_,?_,?_,?_,?_,?_,hAll,hAllB⟩
  · rw [hKeep₂ strideCol (by decide),hS]
  · rw [hKeep₂ payloadLenCol (by decide),hPay₁]
  · rw [hKeep₂ initW (by decide),hpW,hW]
  · rw [hKeep₂ initM (by decide),hpM,hM]
  · rw [hKeep₂ initN (by decide),hpN,hN]
  · intro c hc ht hs hp hn hm hw
    rw [hKeep₂ c ht,hKeep₁ c hs hp hc,hOther c hw hm hn]
  · rw [hPay₁,hpN,hpM,hpW,hN,hM,hW] at hTotal
    exact hTotal

end P13.Diagnostics.Indexed.PhysicalAdapter
