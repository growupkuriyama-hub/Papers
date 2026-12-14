import P13.PhysicalCounting.FleischerJackSourceRead

/-! Read all four declared source fields from the actual DFA input.
The start state and the three dimensions are not supplied as
external registers to the blank-start allocator. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

theorem read_three_fields_at_spans {L width : ℕ} (x : Fin L→Bool) (d : TableFooter)
    (sN sM sW b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (spanN : UnaryInputSpan x sN d.states) (spanM : UnaryInputSpan x sM d.alphabet)
    (spanW : UnaryInputSpan x sW d.bits)
    (adjWM : sM+d.alphabet+1=sW) (adjMN : sN+d.states+1=sM)
    (hLen : ws.length=width) (hl : t b=marker)
    (hData : Rows t (b+1) ws) (hr : t (b+1+128*width)=marker)
    (hZero : value (column initZero ws)=0) (hW : value (column initW ws)=0)
    (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (fitW : d.bits<2^width) (fitM : d.alphabet<2^width) (fitN : d.states<2^width) :
    let i : Fin (L+2) := ⟨sW+d.bits+1,by have := spanW.fits; omega⟩
    let e : Fin (L+2) := ⟨sN,by have := spanN.fits; omega⟩
    let cap := b+1+128*width
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)),
      zs.length=width ∧ Rows u (b+1) zs ∧ u b=marker ∧ u cap=marker ∧
      value (column initW zs)=d.bits ∧ value (column initM zs)=d.alphabet ∧ value (column initN zs)=d.states ∧
      (∀ c,c≠initW→c≠initM→c≠initN→column c zs=column c ws) ∧
      FirstExit threeFooterFields x threeFooterExit (bankAt threeFooterFields.initial i b t)
        as (mapConfig rightPC (mapConfig leftPC (bankAt 3 e b u))) ∧
      BoundedTrace threeFooterFields x cap (bankAt threeFooterFields.initial i b t) as := by
  let W := footerField initZero initW
  let M := footerField initZero initM
  let N := footerField initZero initN
  let f := fun (_ : Fin (FooterRoundControls 128)) => M.initial
  let g := fun (_ : Fin (FooterRoundControls 128+FooterRoundControls 128)) => N.initial
  let iW : Fin (L+2) := ⟨sW,by have := spanW.fits; omega⟩
  let iM : Fin (L+2) := ⟨sM,by have := spanM.fits; omega⟩
  obtain ⟨t₁,ws₁,as,_,hRows₁,hLen₁,hLeft₁,hRight₁,hW',hKeep₁,hEW,hBW⟩ :=
    footer_field_first initZero initW (by decide) x (sW) d.bits b spanW t ws hl hData
      (by rwa [hLen]) hZero (by rwa [hLen,hW,Nat.zero_add])
  rw [hLen] at hBW
  have hz₁ : value (column initZero ws₁)=0 := (congrArg value (hKeep₁ _ (by decide))).trans hZero
  have hm₁ : value (column initM ws₁)=0 := (congrArg value (hKeep₁ _ (by decide))).trans hM
  have hR₁ : ws₁.length=width := hLen₁.trans hLen
  obtain ⟨t₂,ws₂,bs,_,hRows₂,hLen₂,hLeft₂,hRight₂,hM',hKeep₂,hEM,hBM⟩ :=
    footer_field_first initZero initM (by decide) x (sM) d.alphabet b spanM t₁ ws₁ hLeft₁ hRows₁
      (by rwa [hLen₁]) hz₁ (by rwa [hR₁,hm₁,Nat.zero_add])
  have hJoinWM : (⟨sM+d.alphabet+1,by have := spanM.fits; omega⟩ : Fin (L+2))=iW :=
    Fin.ext (by exact adjWM)
  rw [hJoinWM] at hEM hBM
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
    footer_field_first initZero initN (by decide) x (sN) d.states b spanN t₂ ws₂ hLeft₂ hRows₂
      (by rwa [hLen₂]) hz₂ (by rwa [hR₂,hn₂,Nat.zero_add])
  have hJoinMN : (⟨sN+d.states+1,by have := spanN.fits; omega⟩ : Fin (L+2))=iM :=
    Fin.ext (by exact adjMN)
  rw [hJoinMN] at hEN hBN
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

theorem UnaryInputSpan.append_suffix {xs : List Bool} {sep len : ℕ}
    (h : UnaryInputSpan (listInput xs) sep len) (suffix : List Bool) :
    UnaryInputSpan (listInput (xs++suffix)) sep len := by
  have ht := h.fits
  have hp := h.positive
  refine ⟨hp,by rw [List.length_append]; omega,?_,?_⟩
  · change ((xs++suffix)[sep-1]?).getD false=false
    rw [List.getElem?_append_left (by omega)]
    exact h.atZero
  · intro j hj hLt hI
    change ((xs++suffix)[j-1]?).getD false=true
    rw [List.getElem?_append_left (by omega)]
    exact h.atOne j hj hLt (by omega)

def sepStartState {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) : ℕ :=
  (encodeTableFooter (dfaSourceFooter d q₀ final)).length+1

theorem dfa_source_spans {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let F := dfaSourceFooter d q₀ final
    let x := dfaSourceInput d q₀ final
    UnaryInputSpan x (sepStates F) n ∧ UnaryInputSpan x (sepAlphabet F) m ∧
      UnaryInputSpan x (sepWidth F) (tableBitWidth n) ∧ UnaryInputSpan x (sepStartState d q₀ final) q₀.val := by
  let F := dfaSourceFooter d q₀ final
  have ⟨a,b,c⟩ := footer_spans F
  let pre := encodeTableFooter F
  let u := false::List.replicate q₀.val true
  have e : UnaryInputSpan (listInput (pre++u++[])) (pre.length+1) q₀.val :=
    unary_span_append pre [] q₀.val
  have hEq : pre++u++[]=pre++u := by simp
  have hRaw : UnaryInputSpan (listInput (pre++u)) (pre.length+1) q₀.val := hEq ▸ e
  exact ⟨a.append_suffix _,b.append_suffix _,c.append_suffix _,hRaw⟩

abbrev initStartState : Fin 128 := 90

def fourDfaFields :=
  link (footerField initZero initStartState) threeFooterFields
    (footerFieldStop 128) (fun _ => threeFooterFields.initial)

def fourDfaFieldsExit : Fin (FooterRoundControls 128+virtualControls threeFooterFields)→Bool :=
  secondExit threeFooterExit

theorem dfa_fields_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t diagnosticOrigin=marker) (hData : Rows t (diagnosticOrigin+1) ws)
    (hR : t (diagnosticOrigin+1+128*ws.length)=marker)
    (hZ : value (column initZero ws)=0) (hQ : value (column initStartState ws)=0)
    (hW : value (column initW ws)=0) (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) :
    let F := dfaSourceFooter d q₀ final
    let x := dfaSourceInput d q₀ final
    let N := (encodeDfaSource d q₀ final).length
    let i : Fin (N+2) := ⟨N+1,by omega⟩
    let cap := diagnosticOrigin+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls fourDfaFields)) (j : Fin (N+2)),
      Rows u (diagnosticOrigin+1) zs ∧ zs.length=ws.length ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      value (column initStartState zs)=q₀.val ∧ value (column initW zs)=tableBitWidth n ∧
      value (column initM zs)=m ∧ value (column initN zs)=n ∧ j.val=sepStates F ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN → column k zs=column k ws) ∧
      FirstExit fourDfaFields x fourDfaFieldsExit (bankAt fourDfaFields.initial i diagnosticOrigin t)
        as (bankAt p j diagnosticOrigin u) ∧
      BoundedTrace fourDfaFields x cap (bankAt fourDfaFields.initial i diagnosticOrigin t) as := by
  let b := diagnosticOrigin
  let F := dfaSourceFooter d q₀ final
  let x := dfaSourceInput d q₀ final
  let N := (encodeDfaSource d q₀ final).length
  let sq := sepStartState d q₀ final
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let Q := footerField initZero initStartState
  obtain ⟨sn,sm,sw,sqSpan⟩ := dfa_source_spans d q₀ final
  change UnaryInputSpan x (sepStates F) F.states at sn
  change UnaryInputSpan x (sepAlphabet F) F.alphabet at sm
  change UnaryInputSpan x (sepWidth F) F.bits at sw
  change UnaryInputSpan x sq q₀.val at sqSpan
  change N<2^ws.length at hFit
  have hAtEnd : sq+q₀.val=N := by
    dsimp [sq,sepStartState,N,F,encodeDfaSource]
    simp [Nat.add_assoc,Nat.add_comm]
  have hSq : (⟨sq+q₀.val+1,by have := sqSpan.fits; omega⟩ : Fin (N+2))=i :=
    Fin.ext (by change sq+q₀.val+1=N+1; rw [hAtEnd])
  obtain ⟨tQ,wQ,as,_,hDQ,hLenQ,hLQ,hRQ,hValQ,hKeepQ,hEQ,hBQ⟩ :=
    footer_field_first initZero initStartState (by decide) x sq q₀.val b sqSpan t ws hL hData hR hZ
      (by rw [hQ,Nat.zero_add]; have := sqSpan.fits; exact (show q₀.val≤N by omega).trans_lt hFit)
  rw [hSq] at hEQ hBQ
  have hZeroQ := (congrArg value (hKeepQ initZero (by decide))).trans hZ
  have hWQ := (congrArg value (hKeepQ initW (by decide))).trans hW
  have hMQ := (congrArg value (hKeepQ initM (by decide))).trans hM
  have hNQ := (congrArg value (hKeepQ initN (by decide))).trans hN
  obtain ⟨u,zs,bs,hLen,hData',hLeft,hRight,hValW,hValM,hValN,hKeep,hE,hB⟩ :=
    read_three_fields_at_spans x F (sepStates F) (sepAlphabet F) (sepWidth F) b tQ wQ sn sm sw
      rfl rfl hLenQ hLQ hDQ hRQ hZeroQ hWQ hMQ hNQ
      ((by have := sw.fits; have := hFit; omega) : F.bits<2^ws.length)
      ((by have := sm.fits; have := hFit; omega) : F.alphabet<2^ws.length)
      ((by have := sn.fits; have := hFit; omega) : F.states<2^ws.length)
  let f : Fin (FooterRoundControls 128) → Fin (virtualControls threeFooterFields) :=
    fun _ => threeFooterFields.initial
  have hLink :
      resumeConfig f (mapConfig leftPC (bankAt 3 (⟨sq,by have := sqSpan.fits; omega⟩ : Fin (N+2)) b tQ)) =
      bankAt threeFooterFields.initial (⟨sepWidth F+F.bits+1,by have := sw.fits; omega⟩ : Fin (N+2)) b tQ := by
    have h : sq=sepWidth F+F.bits+1 := by
      unfold sq sepStartState F
      rw [footer_length]
    rw [show (⟨sq,by have := sqSpan.fits; omega⟩ : Fin (N+2))=
      ⟨sepWidth F+F.bits+1,by have := sw.fits; omega⟩ from Fin.ext h]
    rfl
  have hAll := linked_first_exit Q threeFooterFields (footerFieldStop 128) threeFooterExit f x
    (0 : Fin 1) hEQ (hLink.symm ▸ hE)
  obtain ⟨hAllB,_⟩ := hEQ.chain_bounded Q threeFooterFields (footerFieldStop 128) f x (0 : Fin 1) hBQ (hLink.symm ▸ hB)
  refine ⟨u,zs,_,rightPC (rightPC (leftPC 3)),⟨sepStates F,by have := sn.fits; omega⟩,
    hData',hLen,hLeft,hRight,?_,hValW,hValM,hValN,rfl,?_,hAll,hAllB⟩
  · rw [hKeep _ (by decide) (by decide) (by decide),hValQ,hQ,Nat.zero_add]
  · exact fun k hq hw hm hn => (hKeep k hw hm hn).trans (hKeepQ k hq)

def blankDfaSource := link (blankWorkspace 22 8) fourDfaFields (blankWorkspaceExit 22 8)
  (fun _ => fourDfaFields.initial)

def blankDfaSourceExit : Fin (workspaceCode+virtualControls fourDfaFields)→Bool :=
  secondExit fourDfaFieldsExit

theorem blank_dfa_source_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let N := (encodeDfaSource d q₀ final).length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let x := dfaSourceInput d q₀ final
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankDfaSource)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth ell ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      value (column initStartState ws)=q₀.val ∧ value (column initW ws)=tableBitWidth n ∧
      value (column initM ws)=m ∧ value (column initN ws)=n ∧ j.val=sepStates (dfaSourceFooter d q₀ final) ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN →
        value (column k ws)=if k.val=0 then N else 0) ∧
      FirstExit blankDfaSource x blankDfaSourceExit (initial blankDfaSource) as (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankDfaSource x cap (initial blankDfaSource) as := by
  let N := (encodeDfaSource d q₀ final).length
  let ell := Length.width N
  let x := dfaSourceInput d q₀ final
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let q := workspaceReadyPC
  let A := blankWorkspace 22 8
  obtain ⟨t,ws,as,hLen,hData,hL,hR,hInit,hE,hB⟩ := blank_workspace_first x 22 8 (by decide)
  have hWidth : ell+22+ell*8=diagnosticRegisterWidth ell := by simp [diagnosticRegisterWidth]; omega
  change ws.length=ell+22+ell*8 at hLen
  rw [hWidth] at hLen
  have hFit : N<2^ws.length := (Length.fits_width N).trans_le
    (Nat.pow_le_pow_right (by decide) (by rw [hLen]; unfold diagnosticRegisterWidth; omega))
  obtain ⟨u,zs,bs,p,j,hRows,hLen',hL',hR',hQ,hW,hM,hN,hJ,hKeep,hExit,hBound⟩ :=
    dfa_fields_first d q₀ final t ws hL hData (by rw [hLen]; rw [←hWidth]; exact hR)
      (hInit initZero) (hInit initStartState) (hInit initW) (hInit initM) (hInit initN) hFit
  let f : Fin workspaceCode → Fin (virtualControls fourDfaFields) := fun _ => fourDfaFields.initial
  have hE' : FirstExit A x (blankWorkspaceExit 22 8) (initial A) as (bankAt q i diagnosticOrigin t) := hE
  have hB' : BoundedTrace A x (128+128*diagnosticRegisterWidth ell) (initial A) as := by
    rw [←hWidth]; exact hB
  rw [hLen] at hBound hR'
  have hAll := linked_first_exit A fourDfaFields (blankWorkspaceExit 22 8) fourDfaFieldsExit f x
    (0 : Fin 1) hE' hExit
  obtain ⟨hAllB,_⟩ := hE'.chain_bounded A fourDfaFields (blankWorkspaceExit 22 8) f x
    (0 : Fin 1) hB' hBound
  exact ⟨u,zs,_,rightPC p,j,hRows,hLen'.trans hLen,hL',hR',hQ,hW,hM,hN,hJ,
    (fun k hq hw hm hn => (congrArg value (hKeep k hq hw hm hn)).trans (hInit k)),hAll,hAllB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
