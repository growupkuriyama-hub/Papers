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

end P13.Diagnostics.Indexed.PhysicalAdapter
