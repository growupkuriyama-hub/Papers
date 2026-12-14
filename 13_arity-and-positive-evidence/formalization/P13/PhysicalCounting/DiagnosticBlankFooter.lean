import P13.PhysicalCounting.DiagnosticReadFooter

/-! Combine the actual blank-workspace routine and physical footer
scan without assumptions about prepared tape contents. This reads
the fields; it does not yet check the product against the payload
length or initialize the remaining diagnostic registers. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

abbrev BlankWorkspaceControl (extra pad : ℕ) :=
  BlankGrowControl extra pad+((2+3)+(2+Wide.size 128))

def blankReadFooter (extra pad : ℕ) :=
  link (blankWorkspace extra pad) threeFooterFields (blankWorkspaceExit extra pad)
    (fun _ => threeFooterFields.initial)

def blankFooterExit (extra pad : ℕ) :
    Fin (BlankWorkspaceControl extra pad+((FooterRoundControls 128+FooterRoundControls 128)+FooterRoundControls 128))→Bool :=
  secondExit threeFooterExit

theorem blank_footer_fields_first (d : TableFooter) (extra pad : ℕ) (hExtra : 0<extra) :
    let len := (encodeTableFooter d).length
    let ell := Length.width len
    let width := ell+extra+ell*pad
    let cap := 128+128*width
    let x := footerInput d
    let e : Fin (len+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
    ∃ (u : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)),
      ws.length=width ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      value (column initW ws)=d.bits ∧ value (column initM ws)=d.alphabet ∧ value (column initN ws)=d.states ∧
      (∀ c,c≠initW→c≠initM→c≠initN→value (column c ws)=if c.val=0 then len else 0) ∧
      FirstExit (blankReadFooter extra pad) x (blankFooterExit extra pad) (initial (blankReadFooter extra pad))
        as (mapConfig rightPC (mapConfig rightPC (mapConfig leftPC (bankAt 3 e diagnosticOrigin u)))) ∧
      BoundedTrace (blankReadFooter extra pad) x cap (initial (blankReadFooter extra pad)) as := by
  let x := footerInput d
  let len := (encodeTableFooter d).length
  let ell := Length.width len
  let width := ell+extra+ell*pad
  let b := diagnosticOrigin
  let i : Fin (len+2) := ⟨len+1,by omega⟩
  let M := blankWorkspace extra pad
  let N := threeFooterFields
  let f := fun (_ : Fin (BlankWorkspaceControl extra pad)) => N.initial
  have hNum : len<2^width :=
    (Length.fits_width len).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [width]; omega))
  have hSize : len=sepWidth d+d.bits := footer_length d
  have fw : d.bits<2^width := by omega
  have fm : d.alphabet<2^width := by unfold sepWidth at hSize; omega
  have fn : d.states<2^width := by unfold sepWidth sepAlphabet at hSize; omega
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hInit,hE,hB⟩ := blank_workspace_first x extra pad hExtra
  have hz : value (column initZero ws)=0 := hInit _
  have hw : value (column initW ws)=0 := hInit _
  have hm : value (column initM ws)=0 := hInit _
  have hn : value (column initN ws)=0 := hInit _
  obtain ⟨u,zs,bs,hSize',hRows',hL',hR',hW,hM,hN,hKeep,hFE,hFB⟩ :=
    read_footer_fields d b t ws hLen hL hRows hR hz hw hm hn fw fm fn
  have hStart : resumeConfig f (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
      (Wide.active (Wide.done false) i b t))))=bankAt N.initial i b t := rfl
  have hAll := linked_first_exit M N (blankWorkspaceExit extra pad) threeFooterExit f x
    (0 : Fin 1) hE (hStart.symm ▸ hFE)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded M N (blankWorkspaceExit extra pad) f x (0 : Fin 1)
    hB (hStart.symm ▸ hFB)
  refine ⟨u,zs,as++0::bs,hSize',hRows',hL',hR',hW,hM,hN,?_,hAll,hAllB⟩
  intro c cw cm cn
  rw [hKeep c cw cm cn,hInit]

end P13.Diagnostics.Indexed.PhysicalAdapter
