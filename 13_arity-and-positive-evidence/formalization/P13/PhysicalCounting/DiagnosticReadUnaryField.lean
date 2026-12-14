import P13.PhysicalCounting.DiagnosticReadFooterCell
import P13.PhysicalLoopExit

/-! A fixed binary footer reader for one unary field. It consumes
the trailing ones by a left move and a real bank increment,
then leaves the input head on the separator zero. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

structure UnaryInputSpan {N : ℕ} (x : Fin N→Bool) (sep len : ℕ) : Prop where
  positive : 0<sep
  fits : sep+len≤N
  atZero : x ⟨sep-1,by omega⟩=false
  atOne : ∀ j,sep<j→j≤sep+len→∀ (h : j-1<N),x ⟨j-1,h⟩=true

theorem UnaryInputSpan.prefix {N : ℕ} {x : Fin N→Bool} {sep len : ℕ}
    (h : UnaryInputSpan x sep len) (k : ℕ) (hk : k≤len) : UnaryInputSpan x sep k :=
  ⟨h.positive,by have := h.fits; omega,h.atZero,fun j a b c => h.atOne j a (by omega) c⟩

theorem unary_zero_symbol {N : ℕ} {x : Fin N→Bool} {sep len : ℕ}
    (h : UnaryInputSpan x sep len) :
    readInput x (⟨sep,by have := h.fits; omega⟩ : Fin (N+2))=.bit false := by
  have hp := h.positive
  have hm := h.fits
  simp [readInput,show sep≠0 by omega,show sep≤N by omega,h.atZero]

theorem unary_one_symbol {N : ℕ} {x : Fin N→Bool} {sep len j : ℕ}
    (h : UnaryInputSpan x sep len) (hj : sep<j) (hj' : j≤sep+len) :
    readInput x (⟨j,by have := h.fits; omega⟩ : Fin (N+2))=.bit true := by
  have hm := h.fits
  simp [readInput,show j≠0 by omega,show j≤N by omega,h.atOne j hj hj']

abbrev FooterRoundControls (C : ℕ) := 4+(2+Wide.size C)

def footerFieldRound {C : ℕ} (zero dst : Fin C) :=
  link readLeftCell (footerIncrement zero dst) leftCellOne (fun _ => (footerIncrement zero dst).initial)

def footerFieldAgain (C : ℕ) : Fin (FooterRoundControls C)→Bool :=
  secondExit (secondExit (Wide.exit (C:=C)))

def footerFieldStop (C : ℕ) : Fin (FooterRoundControls C)→Bool :=
  outcomeExit leftCellZero (fun _ => false)

def footerField {C : ℕ} (zero dst : Fin C) :=
  looping (footerFieldRound zero dst) (footerFieldAgain C)

private theorem footer_round_outcomes (C : ℕ) :
    outcomeExit leftCellZero (secondExit (q:=2) (Wide.exit (C:=C)))=
      fun p => footerFieldAgain C p || footerFieldStop C p := by
  funext p
  cases h : finSumFinEquiv.symm p <;> simp [outcomeExit,secondExit,footerFieldAgain,footerFieldStop,h]

theorem footer_field_first {C N : ℕ} (zero dst : Fin C) (hDistinct : zero≠dst)
    (x : Fin N→Bool) (sep len work : ℕ) (span : UnaryInputSpan x sep len)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t work=marker) (hData : Rows t (work+1) ws) (hr : t (work+1+C*ws.length)=marker)
    (hZero : value (column zero ws)=0) (hFit : value (column dst ws)+len<2^ws.length) :
    let top := work+1+C*ws.length
    let i : Fin (N+2) := ⟨sep+len+1,by have := span.fits; omega⟩
    let e : Fin (N+2) := ⟨sep,by have := span.fits; omega⟩
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      as.length≤len*(4*(C*ws.length)+8)+2 ∧
      Rows u (work+1) zs ∧ zs.length=ws.length ∧ u work=marker ∧ u top=marker ∧
      value (column dst zs)=value (column dst ws)+len ∧
      (∀ c,c≠dst→column c zs=column c ws) ∧
      FirstExit (footerField zero dst) x (footerFieldStop C)
        (bankAt (footerField zero dst).initial i work t) as
        (mapConfig leftPC (bankAt 3 e work u)) ∧
      BoundedTrace (footerField zero dst) x top
        (bankAt (footerField zero dst).initial i work t) as := by
  let P := footerFieldRound zero dst
  let R := footerIncrement zero dst
  let f := fun (_ : Fin 4) => R.initial
  induction len generalizing t ws with
  | zero =>
    let e : Fin (N+2) := ⟨sep,by have := span.fits; omega⟩
    obtain ⟨hCell,hCB⟩ := actual_left_bit x sep (by have := span.fits; omega) work t false (unary_zero_symbol span)
    have hZ : atExit leftCellZero (bankAt 3 e work t)=true := rfl
    obtain ⟨hRound,hRoundB⟩ := outcome_left_replay (B:=work+1+C*ws.length) readLeftCell R leftCellOne leftCellZero
      (secondExit (Wide.exit (C:=C))) f x hCell (hCB.mono (by omega)) hZ
    rw [footer_round_outcomes] at hRound
    have hStop : atExit (footerFieldStop C) (mapConfig leftPC (bankAt 3 e work t))=true := by
      simpa only [footerFieldStop,outcome_left] using hZ
    obtain ⟨hE,hS⟩ := looping_finish P (footerFieldAgain C) (footerFieldStop C) x hRound hRoundB hStop
    exact ⟨t,ws,[0,0],by simp,hData,rfl,hl,hr,by simp,(fun _ _ => rfl),hE,hS⟩
  | succ len ih =>
    let j := sep+(len+1)
    let next : Fin (N+2) := ⟨j,by have := span.fits; dsimp [j]; omega⟩
    let top := work+1+C*ws.length
    obtain ⟨hCell,hCB⟩ := actual_left_bit x j (by have := span.fits; dsimp [j]; omega) work t true
      (unary_one_symbol span (by dsimp [j]; omega : sep<j) (le_rfl : j≤sep+(len+1)))
    obtain ⟨v,bs,steps,hT,hRows,hLen,hL,hEnd,hInc,hKeep,hIn,hIB⟩ :=
      footer_increment_first zero dst x next work t ws hl hData hr hZero (by omega)
    have h1 : atExit leftCellOne (bankAt 2 next work t)=true := rfl
    have h2 : atExit leftCellZero (bankAt 2 next work t)=false := rfl
    have hResume : resumeConfig f (bankAt 2 next work t)=bankAt R.initial next work t := rfl
    obtain ⟨hRound,hRoundS⟩ := outcome_link_replay readLeftCell R leftCellOne leftCellZero (secondExit (Wide.exit (C:=C))) f x
      (0 : Fin 1) hCell (hCB.mono (by change work≤top; dsimp [top]; omega)) h1 h2
      (hResume.symm ▸ hIn) (hResume.symm ▸ hIB)
    rw [footer_round_outcomes] at hRound
    have hSmall := span.prefix len (by omega)
    have hZero' : value (column zero bs)=0 := (congrArg value (hKeep zero hDistinct)).trans hZero
    obtain ⟨u,zs,cs,hTime,hRows',hLen',hL',hEnd',hInc',hKeep',hE,hS⟩ :=
      ih hSmall v bs hL hRows (by rwa [hLen]) hZero' (by rw [hLen,hInc]; omega)
    rw [hLen] at hTime hS hEnd'
    let endP := mapConfig (rightPC (q:=4)) (mapConfig (rightPC (q:=2)) (Wide.active (Wide.done (C:=C) false) next work v))
    have hAgain : atExit (footerFieldAgain C) endP=true := by
      simp only [endP,footerFieldAgain,exit_right_exact]
      simp [Wide.active,Wide.exit,atExit]
    have hNotStop : atExit (footerFieldStop C) endP=false := by
      simp only [endP,footerFieldStop,outcome_right]
      rfl
    have hRestart : restartAt P endP = bankAt (footerField zero dst).initial next work v := rfl
    have hi : j=sep+len+1 := by dsimp [j]; omega
    have hEntry (a : ℕ) (h : a=j) : (⟨a,by have := next.isLt; dsimp [next] at *; omega⟩ : Fin (N+2))=next :=
      Fin.ext h
    have hE' : FirstExit (footerField zero dst) x (footerFieldStop C)
        (restartAt P endP) cs
        (mapConfig leftPC (bankAt 3 (⟨sep,by have := span.fits; omega⟩ : Fin (N+2)) work u)) := by
      rw [hRestart,←hEntry _ hi.symm]
      exact hE
    have hS' : BoundedTrace (footerField zero dst) x top (restartAt P endP) cs := by
      rw [hRestart,←hEntry _ hi.symm]
      exact hS
    obtain ⟨hAll,hAllB⟩ := looping_iteration P (footerFieldAgain C) (footerFieldStop C) x
      (0 : Fin 1) hRound hRoundS hAgain hNotStop hE' hS'
    refine ⟨u,zs,_,?_,hRows',hLen'.trans hLen,hL',hEnd',?_,?_,hAll,hAllB⟩
    · change (([0,0]++0::steps)++0::cs).length≤(len+1)*(4*(C*ws.length)+8)+2
      simp only [List.length_append,List.length_cons,List.length_nil]
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · rw [hInc',hInc]
      omega
    · exact fun c h => (hKeep' c h).trans (hKeep c h)

/-- Advance across a successful loop iteration even when the next
iteration rejects. The endpoint is not misclassified as an exit. -/
private theorem looping_before_iteration {q c n : ℕ} (M : Source q c) (again stop : Fin q→Bool)
    (x : Fin n→Bool) {p u z : Config q n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit M x (fun p => again p || stop p) p as u)
    (hu : atExit again u=true) (hz : atExit stop u=false)
    (hNext : BeforeExit (looping M again) x stop (restartAt M u) bs z) :
    BeforeExit (looping M again) x stop p (as++a::bs) z := by
  induction h with
  | @done p _ =>
    refine .cons hz ?_
    rwa [looping_restart_step M again x p a hu]
  | @more p a' ws u hp _ ih =>
    have hh := Bool.or_eq_false_iff.mp ((atExit_disj again stop p).symm.trans hp)
    refine .cons hh.2 ?_
    rw [looping_step_before M again x p a' hh.1]
    exact ih hu hz hNext

private theorem footer_no_bit_reject {C N : ℕ} (zero dst : Fin C) (x : Fin N→Bool)
    (work : ℕ) (t : ℕ→Symbol) :
    BeforeExit (footerField zero dst) x (footerFieldStop C)
      (bankAt (footerField zero dst).initial (1 : Fin (N+2)) work t) [0,0] (some none) := by
  let P := footerFieldRound zero dst
  let p : Config (FooterRoundControls C) N := mapConfig leftPC (bankAt 0 1 work t)
  let u : Config (FooterRoundControls C) N := mapConfig leftPC (bankAt 1 0 work t)
  have hA : atExit (footerFieldAgain C) p=false := rfl
  have hB : atExit (footerFieldAgain C) u=false := rfl
  have hOp₁ : TwoTrack.step readLeftCell x (bankAt 0 1 work t) 0=bankAt 1 0 work t := by
    simp [TwoTrack.step,readLeftCell,bankAt,move,moveNat,Counter.put_same]
  have hOp₂ : TwoTrack.step readLeftCell x (bankAt 1 0 work t) 0=some none := by
    simp [TwoTrack.step,readLeftCell,bankAt,readInput]
  have hP₁ : TwoTrack.step (footerField zero dst) x p 0=u := by
    rw [footerField,looping_step_before P _ x p 0 hA]
    change TwoTrack.step P x (mapConfig leftPC (bankAt 0 1 work t)) 0=_
    change TwoTrack.step (link readLeftCell (footerIncrement zero dst) leftCellOne
      (fun _ => (footerIncrement zero dst).initial)) x (mapConfig leftPC (bankAt 0 1 work t)) 0=_
    rw [link_first_step _ _ _ _ _ _ _ (by rfl),hOp₁]
  have hP₂ : TwoTrack.step (footerField zero dst) x u 0=some none := by
    rw [footerField,looping_step_before P _ x u 0 hB]
    change TwoTrack.step P x (mapConfig leftPC (bankAt 1 0 work t)) 0=_
    change TwoTrack.step (link readLeftCell (footerIncrement zero dst) leftCellOne
      (fun _ => (footerIncrement zero dst).initial)) x (mapConfig leftPC (bankAt 1 0 work t)) 0=_
    rw [link_first_step _ _ _ _ _ _ _ (by rfl),hOp₂]
    rfl
  change BeforeExit (footerField zero dst) x (footerFieldStop C) p [0,0] (some none)
  refine .cons rfl ?_
  rw [hP₁]
  refine .cons rfl ?_
  rw [hP₂]
  exact .nil _

/-- The physical unary scan that reaches the input's left marker
without finding a separator really rejects, rather than returning
a zero-length field or reusing an earlier separator. -/
theorem footer_field_missing_separator {C N : ℕ} (zero dst : Fin C) (hDistinct : zero≠dst)
    (x : Fin N→Bool) (len work : ℕ) (hInput : len≤N)
    (allOne : ∀ (j : Fin N), j.val<len → x j=true)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t work=marker) (hData : Rows t (work+1) ws) (hr : t (work+1+C*ws.length)=marker)
    (hZero : value (column zero ws)=0) (hFit : value (column dst ws)+len<2^ws.length) :
    ∃ as, BeforeExit (footerField zero dst) x (footerFieldStop C)
      (bankAt (footerField zero dst).initial (⟨len+1,by omega⟩ : Fin (N+2)) work t)
      as (some none) := by
  induction len generalizing t ws with
  | zero => exact ⟨[0,0],footer_no_bit_reject zero dst x work t⟩
  | succ len ih =>
    let P := footerFieldRound zero dst
    let R := footerIncrement zero dst
    let f := fun (_ : Fin 4) => R.initial
    let next : Fin (N+2) := ⟨len+1,by omega⟩
    have hRead : readInput x next=.bit true := by
      have hv : x ⟨len,by omega⟩=true := allOne _ (by simp)
      change readInput x (⟨len+1,by omega⟩ : Fin (N+2))=_
      simp [readInput,hv,show len+1≤N by omega]
    obtain ⟨hCell,hCellB⟩ := actual_left_bit x (len+1) (by omega) work t true hRead
    obtain ⟨v,zs,steps,_,hRows,hLen,hL,hEnd,hInc,hKeep,hE,hB⟩ :=
      footer_increment_first zero dst x next work t ws hl hData hr hZero (by omega)
    have h1 : atExit leftCellOne (bankAt 2 next work t)=true := rfl
    have h2 : atExit leftCellZero (bankAt 2 next work t)=false := rfl
    have hResume : resumeConfig f (bankAt 2 next work t)=bankAt R.initial next work t := rfl
    obtain ⟨hRound,_⟩ := outcome_link_replay (B:=work+1+C*ws.length) readLeftCell R leftCellOne leftCellZero
      (secondExit (Wide.exit (C:=C))) f x (0 : Fin 1) hCell
      (hCellB.mono (by omega)) h1 h2 (hResume.symm ▸ hE) (hResume.symm ▸ hB)
    rw [footer_round_outcomes] at hRound
    let endP := mapConfig (rightPC (q:=4)) (mapConfig (rightPC (q:=2))
      (Wide.active (Wide.done (C:=C) false) next work v))
    have hAgain : atExit (footerFieldAgain C) endP=true := by
      simp only [endP,footerFieldAgain,exit_right_exact]
      simp [Wide.active,Wide.exit,atExit]
    have hNotStop : atExit (footerFieldStop C) endP=false := by
      simp only [endP,footerFieldStop,outcome_right]
      rfl
    have hNextZero := (congrArg value (hKeep zero hDistinct)).trans hZero
    obtain ⟨rest,hRest⟩ := ih (by omega) (fun j hj => allOne j (by omega)) v zs
      hL hRows (by rwa [hLen]) hNextZero (by rw [hInc,hLen]; omega)
    have hRest' : BeforeExit (looping P (footerFieldAgain C)) x (footerFieldStop C)
        (restartAt P endP) rest (some none) := hRest
    exact ⟨_,looping_before_iteration P (footerFieldAgain C) (footerFieldStop C) x
      (0 : Fin 1) hRound hAgain hNotStop hRest'⟩

private theorem first_exit_not_rejection {q c N : ℕ} {M : Source q c} {x : Fin N→Bool}
    {stop : Fin q→Bool} {p u : Config q N} {as : List (Fin c)}
    (h : FirstExit M x stop p as u) : p≠some none := by
  induction h with
  | done h => intro he; subst_vars; cases h
  | more _ _ ih => intro he; subst_vars; exact ih rfl

private theorem rejected_before_exit_forbids_return {q N : ℕ} {M : Source q 1}
    {x : Fin N→Bool} {stop : Fin q→Bool} {p u z : Config q N} {as bs : List (Fin 1)}
    (hFail : BeforeExit M x stop p bs z) (hz : z=some none) (h : FirstExit M x stop p as u) : False := by
  induction hFail generalizing as u with
  | nil => exact first_exit_not_rejection h hz
  | @cons p a bs z hn _ ih =>
    cases h with
    | done he => rw [he] at hn; cases hn
    | @more _ a' as u _ hNext =>
      rw [Subsingleton.elim a' a] at hNext
      exact ih hz hNext

theorem footer_field_no_exit_without_separator {C N : ℕ} (zero dst : Fin C) (hDistinct : zero≠dst)
    (x : Fin N→Bool) (len work : ℕ) (hInput : len≤N)
    (allOne : ∀ (j : Fin N), j.val<len → x j=true)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t work=marker) (hData : Rows t (work+1) ws) (hr : t (work+1+C*ws.length)=marker)
    (hZero : value (column zero ws)=0) (hFit : value (column dst ws)+len<2^ws.length) :
    ¬∃ as u, FirstExit (footerField zero dst) x (footerFieldStop C)
      (bankAt (footerField zero dst).initial (⟨len+1,by omega⟩ : Fin (N+2)) work t) as u := by
  obtain ⟨bs,hFail⟩ := footer_field_missing_separator zero dst hDistinct x len work hInput
    allOne t ws hl hData hr hZero hFit
  rintro ⟨as,u,hExit⟩
  exact rejected_before_exit_forbids_return hFail rfl hExit

theorem footer_rightmost_span {N : ℕ} (x : Fin N→Bool) (len : ℕ) (hInput : len≤N)
    (h : ∃ j : Fin N, j.val<len ∧ x j=false) :
    ∃ sep count, sep+count=len ∧ UnaryInputSpan x sep count := by
  classical
  obtain ⟨j,hLt,hRead⟩ := h
  let Z := (Finset.range len).filter (fun k => streamBit x k=false)
  have hZ : Z.Nonempty := ⟨j.val,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hLt,by simpa [streamBit,j.isLt] using hRead⟩⟩
  let p := Z.max' hZ
  have hP : p∈Z := Finset.max'_mem _ _
  obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hP
  have hpl := Finset.mem_range.mp hp
  let sep := p+1
  let count := len-sep
  have hSize : sep+count=len := by dsimp [sep,count]; omega
  have hSpan : UnaryInputSpan x sep count := by
    refine ⟨by dsimp [sep]; omega,by omega,?_,?_⟩
    · change x ⟨p,by omega⟩=false
      simpa [streamBit,show p<N by omega] using hm
    · intro k hk hu hkN
      by_contra hf
      have hbit : x ⟨k-1,hkN⟩=false := by cases he : x ⟨k-1,hkN⟩ <;> simp [he] at hf ⊢
      have hMem : k-1∈Z := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by simpa [streamBit,hkN] using hbit⟩
      have hLe : k-1≤p := Finset.le_max' _ _ hMem
      dsimp [sep] at hk
      omega
  exact ⟨sep,count,hSize,hSpan⟩

/-- On arbitrary input from a ready bank, this unary field returns
exactly when there is a preceding zero. No well-shaped footer is
assumed in either direction. -/
theorem footer_field_return_iff_separator {C N : ℕ} (zero dst : Fin C) (hDistinct : zero≠dst)
    (x : Fin N→Bool) (len work : ℕ) (hInput : len≤N)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t work=marker) (hData : Rows t (work+1) ws) (hr : t (work+1+C*ws.length)=marker)
    (hZero : value (column zero ws)=0) (hFit : value (column dst ws)+len<2^ws.length) :
    (∃ as u, FirstExit (footerField zero dst) x (footerFieldStop C)
      (bankAt (footerField zero dst).initial (⟨len+1,by omega⟩ : Fin (N+2)) work t) as u) ↔
      ∃ j : Fin N, j.val<len ∧ x j=false := by
  classical
  constructor
  · intro h
    by_contra hx
    have hOne (j : Fin N) (hj : j.val<len) : x j=true := by
      cases he : x j
      · exact (hx ⟨j,hj,he⟩).elim
      · rfl
    exact (footer_field_no_exit_without_separator zero dst hDistinct x len work hInput
      hOne t ws hl hData hr hZero hFit) h
  · rintro ⟨j,hLt,hRead⟩
    obtain ⟨sep,count,hSize,hSpan⟩ := footer_rightmost_span x len hInput ⟨j,hLt,hRead⟩
    obtain ⟨u,zs,as,_,_,_,_,_,_,_,hExit,_⟩ := footer_field_first zero dst hDistinct
      x sep count work hSpan t ws hl hData hr hZero (by omega)
    have hEq : (⟨sep+count+1,by omega⟩ : Fin (N+2))=⟨len+1,by omega⟩ :=
      Fin.ext (by change sep+count+1=len+1; rw [hSize])
    rw [hEq] at hExit
    exact ⟨as,_,hExit⟩

/-- Any return is the same rightmost-separator return, including
the original counter frame. This does not assume a syntactic footer. -/
theorem footer_field_return_frame {C N : ℕ} (zero dst : Fin C) (hDistinct : zero≠dst)
    (x : Fin N→Bool) (len work : ℕ) (hInput : len≤N)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t work=marker) (hData : Rows t (work+1) ws) (hr : t (work+1+C*ws.length)=marker)
    (hZero : value (column zero ws)=0) (hFit : value (column dst ws)+len<2^ws.length)
    {as : List (Fin 1)} {v : Config (FooterRoundControls C) N}
    (h : FirstExit (footerField zero dst) x (footerFieldStop C)
      (bankAt (footerField zero dst).initial (⟨len+1,by omega⟩ : Fin (N+2)) work t) as v) :
    ∃ (sep count : ℕ) (u : ℕ→Symbol) (zs : List (Row C)),
      ∃ hSpan : UnaryInputSpan x sep count, sep+count=len ∧
      v=mapConfig leftPC (bankAt 3 (⟨sep,by have := hSpan.fits; omega⟩ : Fin (N+2)) work u) ∧
      Rows u (work+1) zs ∧ zs.length=ws.length ∧ u work=marker ∧ u (work+1+C*ws.length)=marker ∧
      value (column dst zs)=value (column dst ws)+count ∧
      (∀ c,c≠dst→column c zs=column c ws) := by
  obtain ⟨sep,count,hSum,hSpan⟩ := footer_rightmost_span x len hInput
    ((footer_field_return_iff_separator zero dst hDistinct x len work hInput t ws hl hData hr hZero hFit).mp
      ⟨as,v,h⟩)
  obtain ⟨u,zs,bs,_,hRows,hLen,hL,hR,hC,hKeep,hExit,_⟩ := footer_field_first zero dst hDistinct
    x sep count work hSpan t ws hl hData hr hZero (by omega)
  have hi : (⟨sep+count+1,by omega⟩ : Fin (N+2))=⟨len+1,by omega⟩ :=
    Fin.ext (by change sep+count+1=len+1; rw [hSum])
  rw [hi] at hExit
  exact ⟨sep,count,u,zs,hSpan,hSum,h.unique_end hExit,hRows,hLen,hL,hR,hC,hKeep⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
