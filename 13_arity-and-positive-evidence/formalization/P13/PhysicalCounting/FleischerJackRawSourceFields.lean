import P13.PhysicalCounting.FleischerJackSourceInit
import P13.PhysicalCounting.FleischerJackSourceValidation

/-! Physically load all four source fields on every syntactically
delimited input. The width/length/transition tests are deliberately
not hypotheses of this first-exit contract. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def rawSourceInput (B : DfaSourceFields) := listInput (encodeSourceFields B)
def sepRawStart (B : DfaSourceFields) := (encodeTableFooter B.table).length+1

theorem raw_source_spans (B : DfaSourceFields) :
    let F := B.table
    let x := rawSourceInput B
    UnaryInputSpan x (sepStates F) F.states ∧ UnaryInputSpan x (sepAlphabet F) F.alphabet ∧
      UnaryInputSpan x (sepWidth F) F.bits ∧ UnaryInputSpan x (sepRawStart B) B.start := by
  obtain ⟨a,b,c⟩ := footer_spans B.table
  let pre := encodeTableFooter B.table
  let u := false::List.replicate B.start true
  have e : UnaryInputSpan (listInput (pre++u++[])) (pre.length+1) B.start :=
    unary_span_append pre [] B.start
  have hEq : pre++u++[]=pre++u := by simp
  have hRaw : UnaryInputSpan (listInput (pre++u)) (pre.length+1) B.start := hEq ▸ e
  exact ⟨a.append_suffix _,b.append_suffix _,c.append_suffix _,hRaw⟩

theorem raw_source_fields_first (B : DfaSourceFields)
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t diagnosticOrigin=marker) (hData : Rows t (diagnosticOrigin+1) ws)
    (hR : t (diagnosticOrigin+1+128*ws.length)=marker)
    (hZ : value (column initZero ws)=0) (hQ : value (column initStartState ws)=0)
    (hW : value (column initW ws)=0) (hM : value (column initM ws)=0) (hN : value (column initN ws)=0)
    (hFit : (encodeSourceFields B).length<2^ws.length) :
    let F := B.table
    let x := rawSourceInput B
    let N := (encodeSourceFields B).length
    let i : Fin (N+2) := ⟨N+1,by omega⟩
    let cap := diagnosticOrigin+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls fourDfaFields)) (j : Fin (N+2)),
      Rows u (diagnosticOrigin+1) zs ∧ zs.length=ws.length ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      value (column initStartState zs)=B.start ∧ value (column initW zs)=F.bits ∧
      value (column initM zs)=F.alphabet ∧ value (column initN zs)=F.states ∧ j.val=sepStates F ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN → column k zs=column k ws) ∧
      FirstExit fourDfaFields x fourDfaFieldsExit (bankAt fourDfaFields.initial i diagnosticOrigin t)
        as (bankAt p j diagnosticOrigin u) ∧
      BoundedTrace fourDfaFields x cap (bankAt fourDfaFields.initial i diagnosticOrigin t) as := by
  let b := diagnosticOrigin
  let F := B.table
  let x := rawSourceInput B
  let N := (encodeSourceFields B).length
  let sq := sepRawStart B
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let Q := footerField initZero initStartState
  obtain ⟨sn,sm,sw,sqSpan⟩ := raw_source_spans B
  change UnaryInputSpan x (sepStates F) F.states at sn
  change UnaryInputSpan x (sepAlphabet F) F.alphabet at sm
  change UnaryInputSpan x (sepWidth F) F.bits at sw
  change UnaryInputSpan x sq B.start at sqSpan
  change N<2^ws.length at hFit
  have hAtEnd : sq+B.start=N := by
    dsimp [sq,sepRawStart,N,F,encodeSourceFields]
    simp [Nat.add_assoc,Nat.add_comm]
  have hSq : (⟨sq+B.start+1,by have := sqSpan.fits; omega⟩ : Fin (N+2))=i :=
    Fin.ext (by change sq+B.start+1=N+1; rw [hAtEnd])
  obtain ⟨tQ,wQ,as,_,hDQ,hLenQ,hLQ,hRQ,hValQ,hKeepQ,hEQ,hBQ⟩ :=
    footer_field_first initZero initStartState (by decide) x sq B.start b sqSpan t ws hL hData hR hZ
      (by rw [hQ,Nat.zero_add]; have := sqSpan.fits; exact (show B.start≤N by omega).trans_lt hFit)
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
      unfold sq sepRawStart F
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

theorem blank_raw_source_fields_first (B : DfaSourceFields) :
    let N := (encodeSourceFields B).length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let x := rawSourceInput B
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankDfaSource)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth ell ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      value (column initStartState ws)=B.start ∧ value (column initW ws)=B.table.bits ∧
      value (column initM ws)=B.table.alphabet ∧ value (column initN ws)=B.table.states ∧ j.val=sepStates (B.table) ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN →
        value (column k ws)=if k.val=0 then N else 0) ∧
      FirstExit blankDfaSource x blankDfaSourceExit (initial blankDfaSource) as (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankDfaSource x cap (initial blankDfaSource) as := by
  let N := (encodeSourceFields B).length
  let ell := Length.width N
  let x := rawSourceInput B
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
    raw_source_fields_first B t ws hL hData (by rw [hLen]; rw [←hWidth]; exact hR)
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

theorem parse_source_some_iff_four_separators (raw : List Bool) :
    (parseSourceFields raw).isSome=true ↔ 4≤raw.count false := by
  have hRev : raw.reverse.count false=raw.count false := List.count_reverse
  cases h : peelUnary raw.reverse with
  | none =>
    have hz := (peel_unary_none_iff_no_separator raw.reverse).mp h
    simp [parseSourceFields,h,←hRev,hz]
  | some p =>
    obtain ⟨k,r⟩ := p
    have hs := peel_unary_consumes_separator h
    have hR : r.reverse.count false=r.count false := List.count_reverse
    cases hT : parseTableFooter r.reverse with
    | none =>
      have hSmall : ¬3≤r.count false := by
        intro hl
        have ht := (parse_footer_some_iff_three_separators r.reverse).mpr (hR.symm ▸ hl)
        simp [hT] at ht
      simp [parseSourceFields,h,hT]
      omega
    | some F =>
      have hLong := (parse_footer_some_iff_three_separators r.reverse).mp (by simp [hT])
      simp [parseSourceFields,h,hT]
      omega

/-- Connect the real blank-start program to the raw parser, without
assuming canonical dimensions, start range, or a legal payload. -/
theorem blank_parsed_source_fields_first {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) :
    let N := raw.length
    let ell := Length.width N
    let cap := 128+128*diagnosticRegisterWidth ell
    let x := listInput raw
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankDfaSource)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=diagnosticRegisterWidth ell ∧
      t diagnosticOrigin=marker ∧ t cap=marker ∧
      value (column initStartState ws)=B.start ∧ value (column initW ws)=B.table.bits ∧
      value (column initM ws)=B.table.alphabet ∧ value (column initN ws)=B.table.states ∧
      j.val=sepStates B.table ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN →
        value (column k ws)=if k.val=0 then N else 0) ∧
      FirstExit blankDfaSource x blankDfaSourceExit (initial blankDfaSource) as
        (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankDfaSource x cap (initial blankDfaSource) as := by
  rw [←(parse_source_iff raw B).mp h]
  exact blank_raw_source_fields_first B

end P13.Diagnostics.Indexed.PhysicalAdapter
