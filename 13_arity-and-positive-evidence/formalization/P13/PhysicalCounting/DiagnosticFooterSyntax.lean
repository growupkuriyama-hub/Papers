import P13.PhysicalCounting.DiagnosticBlankFooter
import P13.PhysicalFirstExitInverse

/-! Every actual three-field return needs three distinct input zeros.
This is soundness for arbitrary input from the ready work bank, not
only the canonical encodings of TableFooter. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

theorem three_footer_return_requires_three_zeros {N : ℕ}
    (x : Fin N→Bool) (work : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hl : t work=marker) (hRows : Rows t (work+1) ws) (hr : t (work+1+128*ws.length)=marker)
    (hZero : value (column initZero ws)=0) (hW : value (column initW ws)=0)
    (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (hFit : N<2^ws.length)
    {as : List (Fin 1)} {v}
    (h : FirstExit threeFooterFields x threeFooterExit
      (bankAt threeFooterFields.initial (⟨N+1,by omega⟩ : Fin (N+2)) work t) as v) :
    ∃ (i j k : Fin N), i.val<j.val ∧ j.val<k.val ∧ x i=false ∧ x j=false ∧ x k=false := by
  let W := footerField initZero initW
  let M := footerField initZero initM
  let R := footerField initZero initN
  let F := footerFieldStop 128
  let f := fun (_ : Fin (FooterRoundControls 128)) => M.initial
  let g := fun (_ : Fin (FooterRoundControls 128+FooterRoundControls 128)) => R.initial
  obtain ⟨uWM,uN,bs,a,cs,_,_,hWM,hRN⟩ :=
    linked_first_exit_inv twoFooterFields R (secondExit F) F g x
      (p:=bankAt twoFooterFields.initial (⟨N+1,by omega⟩ : Fin (N+2)) work t) h
  obtain ⟨uW,uM,ds,b,es,_,hEqWM,hRW,hRM⟩ :=
    linked_first_exit_inv W M F F f x
      (p:=bankAt W.initial (⟨N+1,by omega⟩ : Fin (N+2)) work t) hWM
  obtain ⟨sepW,countW,tW,wsW,spanW,hSumW,hRetW,hRowsW,hLenW,hLeftW,hRightW,_,hKeepW⟩ :=
    footer_field_return_frame initZero initW (by decide) x N work le_rfl t ws hl hRows hr hZero
      (by omega) hRW
  have hPosW := spanW.positive
  have hMaxW := spanW.fits
  have hZ1 := (congrArg value (hKeepW initZero (by decide))).trans hZero
  have hM1 := (congrArg value (hKeepW initM (by decide))).trans hM
  have hN1 := (congrArg value (hKeepW initN (by decide))).trans hN
  have hiW : (⟨(sepW-1)+1,by omega⟩ : Fin (N+2))=⟨sepW,by omega⟩ :=
    Fin.ext (by change sepW-1+1=sepW; omega)
  rw [hRetW] at hRM
  have hRM' : FirstExit M x F
      (bankAt M.initial (⟨sepW-1+1,by omega⟩ : Fin (N+2)) work tW) es uM := by
    rw [hiW]
    exact hRM
  obtain ⟨sepM,countM,tM,wsM,spanM,hSumM,hRetM,hRowsM,hLenM,hLeftM,hRightM,_,hKeepM⟩ :=
    footer_field_return_frame initZero initM (by decide) x (sepW-1) work (by omega) tW wsW
      hLeftW hRowsW (by rwa [hLenW]) hZ1 (by rw [hM1,hLenW]; omega) hRM'
  have hPosM := spanM.positive
  have hZ2 := (congrArg value (hKeepM initZero (by decide))).trans hZ1
  have hN2 := (congrArg value (hKeepM initN (by decide))).trans hN1
  have hiM : (⟨sepM-1+1,by omega⟩ : Fin (N+2))=⟨sepM,by omega⟩ :=
    Fin.ext (by change sepM-1+1=sepM; omega)
  rw [hEqWM,hRetM] at hRN
  have hRN' : FirstExit R x F
      (bankAt R.initial (⟨sepM-1+1,by omega⟩ : Fin (N+2)) work tM) cs uN := by
    rw [hiM]
    exact hRN
  obtain ⟨sepN,countN,tN,wsN,spanN,hSumN,_,_,_,_,_,_,_⟩ :=
    footer_field_return_frame initZero initN (by decide) x (sepM-1) work (by omega) tM wsM
      hLeftM hRowsM (by rwa [hLenM]) hZ2 (by rw [hN2,hLenM,hLenW]; omega) hRN'
  have hPosN := spanN.positive
  exact ⟨⟨sepN-1,by omega⟩,⟨sepM-1,by omega⟩,⟨sepW-1,by omega⟩,
    by change sepN-1<sepM-1; omega,by change sepM-1<sepW-1; omega,
    spanN.atZero,spanM.atZero,spanW.atZero⟩

private theorem zero_precedes_or_is_separator {N sep count : ℕ} {x : Fin N→Bool}
    (span : UnaryInputSpan x sep count) (a : Fin N) (hLt : a.val<sep+count) (h : x a=false) :
    a.val<sep := by
  by_contra hFail
  have hx := span.atOne (a.val+1) (by omega) (by omega) (by omega)
  have he : (⟨a.val+1-1,by omega⟩ : Fin N)=a := Fin.ext (by simp)
  rw [he,h] at hx
  cases hx

theorem three_footer_returns_iff_three_zeros {N : ℕ}
    (x : Fin N→Bool) (work : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hl : t work=marker) (hRows : Rows t (work+1) ws) (hr : t (work+1+128*ws.length)=marker)
    (hZero : value (column initZero ws)=0) (hW : value (column initW ws)=0)
    (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (hFit : N<2^ws.length) :
    (∃ as v, FirstExit threeFooterFields x threeFooterExit
      (bankAt threeFooterFields.initial (⟨N+1,by omega⟩ : Fin (N+2)) work t) as v) ↔
      ∃ (i j k : Fin N), i.val<j.val ∧ j.val<k.val ∧ x i=false ∧ x j=false ∧ x k=false := by
  constructor
  · rintro ⟨as,v,h⟩
    exact three_footer_return_requires_three_zeros x work t ws hl hRows hr hZero hW hM hN hFit h
  · rintro ⟨i,j,k,hIJ,hJK,hi,hj,hk⟩
    obtain ⟨sepW,countW,hSumW,spanW⟩ := footer_rightmost_span x N le_rfl ⟨k,k.isLt,hk⟩
    have hkW := zero_precedes_or_is_separator spanW k (by rw [hSumW]; exact k.isLt) hk
    obtain ⟨sepM,countM,hSumM,spanM⟩ := footer_rightmost_span x (sepW-1) (by omega)
      ⟨j,by omega,hj⟩
    have hjM := zero_precedes_or_is_separator spanM j (by rw [hSumM]; omega) hj
    obtain ⟨sepN,countN,hSumN,spanN⟩ := footer_rightmost_span x (sepM-1) (by omega)
      ⟨i,by omega,hi⟩
    have hpW := spanW.positive
    have hpM := spanM.positive
    let W := footerField initZero initW
    let M := footerField initZero initM
    let R := footerField initZero initN
    let F := footerFieldStop 128
    let f := fun (_ : Fin (FooterRoundControls 128)) => M.initial
    let g := fun (_ : Fin (FooterRoundControls 128+FooterRoundControls 128)) => R.initial
    obtain ⟨uW,wsW,as,_,hRowsW,hLenW,hLW,hRW,_,hKeepW,hEW,_⟩ :=
      footer_field_first initZero initW (by decide) x sepW countW work spanW t ws
        hl hRows hr hZero (by omega)
    have hZ1 := (congrArg value (hKeepW initZero (by decide))).trans hZero
    have hM1 := (congrArg value (hKeepW initM (by decide))).trans hM
    have hN1 := (congrArg value (hKeepW initN (by decide))).trans hN
    obtain ⟨uM,wsM,bs,_,hRowsM,hLenM,hLM,hRM,_,hKeepM,hEM,_⟩ :=
      footer_field_first initZero initM (by decide) x sepM countM work spanM uW wsW
        hLW hRowsW (by rwa [hLenW]) hZ1 (by rw [hM1,hLenW]; omega)
    have hZ2 := (congrArg value (hKeepM initZero (by decide))).trans hZ1
    have hN2 := (congrArg value (hKeepM initN (by decide))).trans hN1
    obtain ⟨uN,wsN,cs,_,_,_,_,_,_,_,hEN,_⟩ :=
      footer_field_first initZero initN (by decide) x sepN countN work spanN uM wsM
        hLM hRowsM (by rwa [hLenM]) hZ2 (by rw [hN2,hLenM,hLenW]; omega)
    have hiW : (⟨sepW+countW+1,by omega⟩ : Fin (N+2))=⟨N+1,by omega⟩ :=
      Fin.ext (by change sepW+countW+1=N+1; omega)
    have hiM : (⟨sepM+countM+1,by omega⟩ : Fin (N+2))=⟨sepW,by omega⟩ :=
      Fin.ext (by change sepM+countM+1=sepW; omega)
    have hiN : (⟨sepN+countN+1,by omega⟩ : Fin (N+2))=⟨sepM,by omega⟩ :=
      Fin.ext (by change sepN+countN+1=sepM; omega)
    rw [hiW] at hEW
    rw [hiM] at hEM
    rw [hiN] at hEN
    have hWM := linked_first_exit W M F F f x (0 : Fin 1) hEW hEM
    have hAll := linked_first_exit twoFooterFields R (secondExit F) F g x (0 : Fin 1) hWM hEN
    exact ⟨_,_,hAll⟩

/-- Exact syntactic success of the actual blank-start reader on
arbitrary input. The arithmetic shape and the numeric cell range
tests remain separate phases. -/
theorem blank_footer_returns_iff_three_zeros {N : ℕ} (x : Fin N→Bool) :
    (∃ as v, FirstExit (blankReadFooter 22 8) x (blankFooterExit 22 8)
      (initial (blankReadFooter 22 8)) as v) ↔
      ∃ (i j k : Fin N), i.val<j.val ∧ j.val<k.val ∧ x i=false ∧ x j=false ∧ x k=false := by
  let A := blankWorkspace 22 8
  let f := fun (_ : Fin (BlankWorkspaceControl 22 8)) => threeFooterFields.initial
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hInit,hE,hB⟩ := blank_workspace_first x 22 8 (by decide)
  have hFit : N<2^ws.length := (Length.fits_width N).trans_le
    (Nat.pow_le_pow_right (by decide) (by rw [hLen]; omega))
  have hRead := three_footer_returns_iff_three_zeros x diagnosticOrigin t ws hL hRows
    (by rw [hLen]; exact hR) (hInit initZero) (hInit initW) (hInit initM) (hInit initN) hFit
  constructor
  · rintro ⟨bs,v,h⟩
    obtain ⟨s,u,ps,a,rs,_,_,hA,hN⟩ :=
      linked_first_exit_inv A threeFooterFields (blankWorkspaceExit 22 8) threeFooterExit f x
        (p:=initial A) h
    rw [hA.unique_end hE] at hN
    exact hRead.mp ⟨rs,u,hN⟩
  · intro h
    obtain ⟨bs,v,hN⟩ := hRead.mpr h
    exact ⟨_,_,linked_first_exit A threeFooterFields (blankWorkspaceExit 22 8) threeFooterExit
      f x (0 : Fin 1) hE hN⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
