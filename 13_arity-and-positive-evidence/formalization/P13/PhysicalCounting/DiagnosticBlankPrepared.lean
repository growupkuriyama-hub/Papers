import P13.PhysicalCounting.DiagnosticPreparedBank

/-! Blank start through the exact numerical entry bank, on the
well-shaped positive table representation. The input head is at
the first footer delimiter. In particular, this is not yet a call
of the verifier on the raw table: that input interface is separate. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def blankShapePhase : BankPhase := ⟨_,blankShapeCheck 22 8,blankShapeExit 22 8⟩

def blankPreparePhase := blankShapePhase.thenDo (bankPlan prepareBankPlan)

abbrev blankPrepare := blankPreparePhase.source
abbrev blankPrepareExit := blankPreparePhase.exit

private theorem shape_registers (ws : List (Row 128)) (n m w input : ℕ)
    (hs : value (column strideCol ws)=m*w) (hp : value (column payloadLenCol ws)=n*(m*w))
    (hw : value (column initW ws)=w) (hm : value (column initM ws)=m)
    (hn : value (column initN ws)=n) (ht : value (column totalCol ws)=n*(m*w)+(n+m+w+3))
    (hRest : ∀ c,c≠productScratch → c≠totalCol → c≠strideCol → c≠payloadLenCol →
      c≠initN → c≠initM → c≠initW → value (column c ws)=if c.val=0 then input else 0) :
    bankNumbers ws=shapeNumbers n m w input (bankNumbers ws productScratch) := by
  funext k
  unfold bankNumbers shapeNumbers
  split
  next _ h =>
    have hk : k=(0 : Fin 128) := Fin.ext h
    subst k
    simpa using hRest 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  next _ h => rw [(Fin.ext h : k=initW)]; exact hw
  next _ h => rw [(Fin.ext h : k=initM)]; exact hm
  next _ h => rw [(Fin.ext h : k=strideCol)]; exact hs
  next _ h => rw [(Fin.ext h : k=initN)]; exact hn
  next _ h => rw [(Fin.ext h : k=productScratch)]
  next _ h => rw [(Fin.ext h : k=payloadLenCol)]; exact hp
  next _ h => rw [(Fin.ext h : k=totalCol)]; exact ht
  next _ h0 h49 h50 h51 h53 h72 h73 h74 =>
    exact (hRest _ (fun h => h72 (congrArg Fin.val h)) (fun h => h74 (congrArg Fin.val h))
      (fun h => h51 (congrArg Fin.val h)) (fun h => h73 (congrArg Fin.val h))
      (fun h => h53 (congrArg Fin.val h)) (fun h => h50 (congrArg Fin.val h))
      (fun h => h49 (congrArg Fin.val h))).trans (if_neg h0)

set_option maxHeartbeats 1300000 in
theorem blank_prepared_bank_first (d : TableFooter) (hn : 0<d.states) (hm : 0<d.alphabet) (hw : 0<d.bits)
    (hShape : d.payload.length=d.states*(d.alphabet*d.bits)) :
    let N := (encodeTableFooter d).length
    let ell := Length.width N
    let W := diagnosticRegisterWidth ell
    let e : Fin (N+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
    let cap := 128+128*W
    let x := footerInput d
    ∃ (u : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)) (p : Fin (bankPlan prepareBankPlan).controls),
      ws.length=W ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      DiagnosticColumns.initialValues d.states d.alphabet d.bits ws ∧
      FirstExit blankPrepare x blankPrepareExit (initial blankPrepare) as
        (mapConfig rightPC (bankAt p e diagnosticOrigin u)) ∧
      BoundedTrace blankPrepare x cap (initial blankPrepare) as := by
  let N := (encodeTableFooter d).length
  let ell := Length.width N
  let W := diagnosticRegisterWidth ell
  let e : Fin (N+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
  let cap := 128+128*W
  let x := footerInput d
  let b := diagnosticOrigin
  let A := blankShapeCheck 22 8
  let B := bankPlan prepareBankPlan
  let f : Fin blankShapePhase.controls → Fin B.controls := fun _ => B.source.initial
  have hW : ell+22+ell*8=W := by unfold W diagnosticRegisterWidth; omega
  obtain ⟨flag,t,ws,as,hOK,hLen,hRows,hL,hR,hS,hP,hw',hm',hn',hRest,hTotal,hE,hB⟩ :=
    blank_shape_first d 22 8 (by decide) (by decide)
  have hb : flag=false := hOK.mpr hShape
  subst flag
  rw [hW] at hLen hR hB
  have hStart := shape_registers ws d.states d.alphabet d.bits N hS hP hw' hm' hn' hTotal hRest
  have hInput : d.states*(d.alphabet*d.bits)<2^ell := by
    have h := footer_length d
    unfold sepWidth sepAlphabet sepStates at h
    have hN : d.payload.length≤N := by dsimp [N]; omega
    rw [←hShape]
    exact hN.trans_lt (Length.fits_width N)
  have hFit := (diagnostic_numeric_capacity hn hm hw hInput).1
  obtain ⟨u,zs,bs,p,hData,hZ,hL',hR',hVals,hExit,hBound⟩ :=
    prepared_bank_first x e b t ws d.states d.alphabet d.bits N (bankNumbers ws productScratch)
      hn hm (by rwa [hLen]) hL hRows (by rw [hLen]; exact hR) hStart
  have hEntry : resumeConfig f (mapConfig rightPC (mapConfig rightPC (Wide.active (Wide.done false) e b t)))=
      bankAt B.source.initial e b t := rfl
  rw [hLen] at hR' hBound
  have hEE := linked_first_exit A B.source (blankShapeExit 22 8) B.exit f x (0 : Fin 1) hE (hEntry.symm ▸ hExit)
  obtain ⟨hBB,_⟩ := hE.chain_bounded A B.source (blankShapeExit 22 8) f x (0 : Fin 1) hB (hEntry.symm ▸ hBound)
  exact ⟨u,zs,as++0::bs,p,hZ.trans hLen,hData,hL',hR',hVals,hEE,hBB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
