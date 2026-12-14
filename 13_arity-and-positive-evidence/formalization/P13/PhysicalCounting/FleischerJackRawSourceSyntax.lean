import P13.PhysicalCounting.FleischerJackRawSourceFields
import P13.PhysicalFirstExitInverse

/-! Necessity of four distinct input separators for an actual
blank-start source header return on arbitrary input. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private theorem three_fields_require_left_zeros {N : ℕ}
    (x : Fin N→Bool) (p : ℕ) (hp : p≤N) (work : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hl : t work=marker) (hRows : Rows t (work+1) ws) (hr : t (work+1+128*ws.length)=marker)
    (hZero : value (column initZero ws)=0) (hW : value (column initW ws)=0)
    (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (hFit : N<2^ws.length)
    {as : List (Fin 1)} {v}
    (h : FirstExit threeFooterFields x threeFooterExit
      (bankAt threeFooterFields.initial (⟨p+1,by omega⟩ : Fin (N+2)) work t) as v) :
    ∃ (i j k : Fin N), i.val<j.val ∧ j.val<k.val ∧ k.val<p ∧ x i=false ∧ x j=false ∧ x k=false := by
  let W := footerField initZero initW
  let M := footerField initZero initM
  let R := footerField initZero initN
  let F := footerFieldStop 128
  let f := fun (_ : Fin (FooterRoundControls 128)) => M.initial
  let g := fun (_ : Fin (FooterRoundControls 128+FooterRoundControls 128)) => R.initial
  obtain ⟨uWM,uN,bs,a,cs,_,_,hWM,hRN⟩ :=
    linked_first_exit_inv twoFooterFields R (secondExit F) F g x
      (p:=bankAt twoFooterFields.initial (⟨p+1,by omega⟩ : Fin (N+2)) work t) h
  obtain ⟨uW,uM,ds,b,es,_,hEqWM,hRW,hRM⟩ :=
    linked_first_exit_inv W M F F f x
      (p:=bankAt W.initial (⟨p+1,by omega⟩ : Fin (N+2)) work t) hWM
  obtain ⟨sepW,countW,tW,wsW,spanW,hSumW,hRetW,hRowsW,hLenW,hLeftW,hRightW,_,hKeepW⟩ :=
    footer_field_return_frame initZero initW (by decide) x p work hp t ws hl hRows hr hZero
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
    by change sepW-1<p; omega,
    spanN.atZero,spanM.atZero,spanW.atZero⟩


theorem blank_source_return_requires_four_zeros {N : ℕ} (x : Fin N→Bool)
    {as : List (Fin 1)} {v}
    (h : FirstExit blankDfaSource x blankDfaSourceExit (initial blankDfaSource) as v) :
    ∃ (i j k l : Fin N), i.val<j.val ∧ j.val<k.val ∧ k.val<l.val ∧
      x i=false ∧ x j=false ∧ x k=false ∧ x l=false := by
  let A := blankWorkspace 22 8
  let Q := footerField initZero initStartState
  let f := fun (_ : Fin (BlankWorkspaceControl 22 8)) => fourDfaFields.initial
  let g := fun (_ : Fin (FooterRoundControls 128)) => threeFooterFields.initial
  let F := footerFieldStop 128
  let b := diagnosticOrigin
  let p : Fin (N+2) := ⟨N+1,by omega⟩
  obtain ⟨t,ws,bs,hLen,hRows,hL,hR,hInit,hE,_⟩ := blank_workspace_first x 22 8 (by decide)
  obtain ⟨uB,uH,cs,_,ds,_,_,hB,hH⟩ :=
    linked_first_exit_inv A fourDfaFields (blankWorkspaceExit 22 8) fourDfaFieldsExit f x
      (p:=initial A) h
  rw [hB.unique_end hE] at hH
  have hH' : FirstExit fourDfaFields x fourDfaFieldsExit (bankAt fourDfaFields.initial p b t) ds uH := hH
  obtain ⟨uQ,uR,es,_,fs,_,_,hQ,hT⟩ :=
    linked_first_exit_inv Q threeFooterFields F threeFooterExit g x
      (p:=bankAt Q.initial p b t) hH'
  have hFit : N<2^ws.length := (Length.fits_width N).trans_le
    (Nat.pow_le_pow_right (by decide) (by rw [hLen]; omega))
  obtain ⟨sep,count,t',zs,span,hSum,hRet,hRows',hLen',hl',hr',_,kept⟩ :=
    footer_field_return_frame initZero initStartState (by decide) x N b le_rfl t ws
      hL hRows (by rw [hLen]; exact hR) (hInit initZero)
      (by rw [hInit initStartState]; exact (Nat.zero_add N).symm ▸ hFit) hQ
  have hP := span.positive
  have hEq : (⟨(sep-1)+1,by omega⟩ : Fin (N+2))=⟨sep,by omega⟩ := Fin.ext (by simp; omega)
  rw [hRet] at hT
  have hT' : FirstExit threeFooterFields x threeFooterExit
      (bankAt threeFooterFields.initial (⟨(sep-1)+1,by omega⟩ : Fin (N+2)) b t') fs uR := by
    rw [hEq]
    exact hT
  obtain ⟨i,j,k,hij,hjk,hks,hi,hj,hk⟩ :=
    three_fields_require_left_zeros x (sep-1) (by omega) b t' zs
      hl' hRows' (by rwa [hLen'])
      ((congrArg value (kept _ (by decide))).trans (hInit initZero))
      ((congrArg value (kept _ (by decide))).trans (hInit initW))
      ((congrArg value (kept _ (by decide))).trans (hInit initM))
      ((congrArg value (kept _ (by decide))).trans (hInit initN))
      (by rwa [hLen']) hT'
  exact ⟨i,j,k,⟨sep-1,by omega⟩,hij,hjk,hks,hi,hj,hk,span.atZero⟩

private theorem four_physical_zeros_imply_count {N : ℕ} (x : Fin N→Bool)
    (i j k l : Fin N) (hij : i.val<j.val) (hjk : j.val<k.val) (hkl : k.val<l.val)
    (hi : x i=false) (hj : x j=false) (hk : x k=false) (hl : x l=false) :
    4≤(List.ofFn x).count false := by
  let rawIndices := (List.finRange N).filter (fun p => x p==false)
  have hNodup : rawIndices.Nodup := (List.nodup_finRange N).filter _
  have hIJ : i≠j := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
  have hIK : i≠k := fun h => (Nat.ne_of_lt (hij.trans hjk)) (congrArg Fin.val h)
  have hIL : i≠l := fun h => (Nat.ne_of_lt ((hij.trans hjk).trans hkl)) (congrArg Fin.val h)
  have hJK : j≠k := fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h)
  have hJL : j≠l := fun h => (Nat.ne_of_lt (hjk.trans hkl)) (congrArg Fin.val h)
  have hKL : k≠l := fun h => (Nat.ne_of_lt hkl) (congrArg Fin.val h)
  have hSub : ({i,j,k,l} : Finset (Fin N)) ⊆ rawIndices.toFinset := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [rawIndices,hi,hj,hk,hl]
  have hCount := Finset.card_le_card hSub
  have hCard : ({i,j,k,l} : Finset (Fin N)).card=4 := by
    rw [Finset.card_insert_of_not_mem (by simp [hIJ,hIK,hIL]),
      Finset.card_insert_of_not_mem (by simp [hJK,hJL]),
      Finset.card_insert_of_not_mem (by simp [hKL]),Finset.card_singleton]
  rw [hCard,List.toFinset_card_of_nodup hNodup] at hCount
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  exact hCount

private theorem list_input_to_list (raw : List Bool) :
    List.ofFn (listInput raw)=raw := by
  have hf : listInput raw=(fun j : Fin raw.length => raw[j.val]) := by
    funext j
    exact congrArg (·.getD false) (List.getElem?_eq_getElem j.isLt)
  rw [hf,List.ofFn_getElem]

private theorem parsed_of_four (raw : List Bool)
    (i j k l : Fin raw.length) (hij : i.val<j.val) (hjk : j.val<k.val) (hkl : k.val<l.val)
    (hi : listInput raw i=false) (hj : listInput raw j=false)
    (hk : listInput raw k=false) (hl : listInput raw l=false) :
    (parseSourceFields raw).isSome=true := by
  apply (parse_source_some_iff_four_separators raw).mpr
  have h := four_physical_zeros_imply_count (N:=raw.length) (listInput raw) i j k l hij hjk hkl hi hj hk hl
  rwa [list_input_to_list] at h

theorem blank_source_returns_iff_parses (raw : List Bool) :
    (∃ as v, FirstExit blankDfaSource (listInput raw) blankDfaSourceExit
      (initial blankDfaSource) as v) ↔ (parseSourceFields raw).isSome=true := by
  constructor
  · rintro ⟨as,v,h⟩
    obtain ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk,hl⟩ :=
      blank_source_return_requires_four_zeros (N:=raw.length) (listInput raw) h
    exact parsed_of_four raw i j k l hij hjk hkl hi hj hk hl
  · intro h
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t,ws,as,p,j,_,_,_,_,_,_,_,_,_,_,he,_⟩ := blank_parsed_source_fields_first (raw:=raw) hB
    exact ⟨as,bankAt p j diagnosticOrigin t,he⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
