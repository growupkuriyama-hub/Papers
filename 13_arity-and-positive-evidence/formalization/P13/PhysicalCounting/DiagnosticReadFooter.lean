import P13.PhysicalCounting.DiagnosticFooterSpans

/-! Decode all three footer fields on the physical input tape,
without moving either head during the linked handoffs. On the
last separator the three real columns contain w, m and n. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

abbrev initZero : Fin 128 := 44
abbrev initW : Fin 128 := 49
abbrev initM : Fin 128 := 50
abbrev initN : Fin 128 := 53

def twoFooterFields := link (footerField initZero initW) (footerField initZero initM)
  (footerFieldStop 128) (fun _ => (footerField initZero initM).initial)

def threeFooterFields := link twoFooterFields (footerField initZero initN)
  (secondExit (footerFieldStop 128)) (fun _ => (footerField initZero initN).initial)

def threeFooterExit : Fin ((FooterRoundControls 128+FooterRoundControls 128)+FooterRoundControls 128)→Bool :=
  secondExit (footerFieldStop 128)

theorem read_footer_fields {width : ℕ} (d : TableFooter) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row 128)) (hLen : ws.length=width) (hl : t b=marker)
    (hData : Rows t (b+1) ws) (hr : t (b+1+128*width)=marker)
    (hZero : value (column initZero ws)=0) (hW : value (column initW ws)=0)
    (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (fitW : d.bits<2^width) (fitM : d.alphabet<2^width) (fitN : d.states<2^width) :
    let len := (encodeTableFooter d).length
    let i : Fin (len+2) := ⟨len+1,by omega⟩
    let e : Fin (len+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
    let cap := b+1+128*width
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)),
      zs.length=width ∧ Rows u (b+1) zs ∧ u b=marker ∧ u cap=marker ∧
      value (column initW zs)=d.bits ∧ value (column initM zs)=d.alphabet ∧ value (column initN zs)=d.states ∧
      (∀ c,c≠initW→c≠initM→c≠initN→column c zs=column c ws) ∧
      FirstExit threeFooterFields (footerInput d) threeFooterExit (bankAt threeFooterFields.initial i b t)
        as (mapConfig rightPC (mapConfig leftPC (bankAt 3 e b u))) ∧
      BoundedTrace threeFooterFields (footerInput d) cap (bankAt threeFooterFields.initial i b t) as := by
  let x := footerInput d
  let len := (encodeTableFooter d).length
  let cap := b+1+128*width
  let i : Fin (len+2) := ⟨len+1,by omega⟩
  let W := footerField initZero initW
  let M := footerField initZero initM
  let N := footerField initZero initN
  let f := fun (_ : Fin (FooterRoundControls 128)) => M.initial
  let g := fun (_ : Fin (FooterRoundControls 128+FooterRoundControls 128)) => N.initial
  obtain ⟨spanN,spanM,spanW⟩ := footer_spans d
  let iW : Fin (len+2) := ⟨sepWidth d,by have := spanW.fits; omega⟩
  let iM : Fin (len+2) := ⟨sepAlphabet d,by have := spanM.fits; omega⟩
  obtain ⟨t₁,ws₁,as,_,hRows₁,hLen₁,hLeft₁,hRight₁,hW',hKeep₁,hEW,hBW⟩ :=
    footer_field_first initZero initW (by decide) x (sepWidth d) d.bits b spanW t ws hl hData
      (by rwa [hLen]) hZero (by rwa [hLen,hW,Nat.zero_add])
  have hStart : (⟨sepWidth d+d.bits+1,by have := spanW.fits; omega⟩ : Fin (len+2))=i :=
    Fin.ext (by dsimp [i,len]; rw [footer_length])
  rw [hStart,hLen] at hBW
  rw [hStart] at hEW
  have hz₁ : value (column initZero ws₁)=0 := (congrArg value (hKeep₁ _ (by decide))).trans hZero
  have hm₁ : value (column initM ws₁)=0 := (congrArg value (hKeep₁ _ (by decide))).trans hM
  have hR₁ : ws₁.length=width := hLen₁.trans hLen
  obtain ⟨t₂,ws₂,bs,_,hRows₂,hLen₂,hLeft₂,hRight₂,hM',hKeep₂,hEM,hBM⟩ :=
    footer_field_first initZero initM (by decide) x (sepAlphabet d) d.alphabet b spanM t₁ ws₁ hLeft₁ hRows₁
      (by rwa [hLen₁]) hz₁ (by rwa [hR₁,hm₁,Nat.zero_add])
  rw [hR₁] at hBM
  have hLink : resumeConfig f (mapConfig leftPC (bankAt 3 iW b t₁))=
      bankAt M.initial iW b t₁ := rfl
  have hAll₁ := linked_first_exit W M (footerFieldStop 128) (footerFieldStop 128) f x
    (0 : Fin 1) hEW (hLink.symm ▸ hEM)
  obtain ⟨hAllB₁,_⟩ := hEW.chain_bounded W M (footerFieldStop 128) f x (0 : Fin 1)
    hBW (hLink.symm ▸ hBM)
  have hz₂ : value (column initZero ws₂)=0 := (congrArg value (hKeep₂ _ (by decide))).trans hz₁
  have hn₂ : value (column initN ws₂)=0 :=
    (congrArg value ((hKeep₂ _ (by decide)).trans (hKeep₁ _ (by decide)))).trans hN
  have hR₂ : ws₂.length=width := hLen₂.trans hR₁
  obtain ⟨u,zs,cs,_,hRows₃,hLen₃,hLeft₃,hRight₃,hN',hKeep₃,hEN,hBN⟩ :=
    footer_field_first initZero initN (by decide) x (sepStates d) d.states b spanN t₂ ws₂ hLeft₂ hRows₂
      (by rwa [hLen₂]) hz₂ (by rwa [hR₂,hn₂,Nat.zero_add])
  rw [hR₂] at hBN
  have hLink₂ : resumeConfig g (mapConfig rightPC (mapConfig leftPC (bankAt 3 iM b t₂)))=
      bankAt N.initial iM b t₂ := rfl
  have hAll := linked_first_exit twoFooterFields N (secondExit (footerFieldStop 128)) (footerFieldStop 128) g x
    (0 : Fin 1) hAll₁ (hLink₂.symm ▸ hEN)
  obtain ⟨hAllB,_⟩ := hAll₁.chain_bounded twoFooterFields N (secondExit (footerFieldStop 128)) g x
    (0 : Fin 1) hAllB₁ (hLink₂.symm ▸ hBN)
  refine ⟨u,zs,(as++0::bs)++0::cs,hLen₃.trans hR₂,hRows₃,hLeft₃,?_,?_,?_,?_,?_,hAll,hAllB⟩
  · rwa [hLen₂,hLen₁,hLen] at hRight₃
  · rw [hKeep₃ _ (by decide),hKeep₂ _ (by decide),hW',hW,Nat.zero_add]
  · rw [hKeep₃ _ (by decide),hM',hm₁,Nat.zero_add]
  · rw [hN',hn₂,Nat.zero_add]
  · exact fun c hw hm hn => (hKeep₃ c hn).trans ((hKeep₂ c hm).trans (hKeep₁ c hw))

end P13.Diagnostics.Indexed.PhysicalAdapter
