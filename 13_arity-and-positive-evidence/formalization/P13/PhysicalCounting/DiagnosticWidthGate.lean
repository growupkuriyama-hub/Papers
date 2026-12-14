import P13.PhysicalCounting.DiagnosticWidthBank
import P13.PhysicalCounting.DiagnosticClosedInterval

/-! The exact width gate on a positive prepared footer bank. The
continuation cannot enter on either invalid width. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open TwoTrack.CommandLoop
open DiagnosticColumns

def widthComparison := intervalDriver widthLo widthHi initW widthScratch

def widthBankAdvance :=
  link widthBank.source (fixedAdvance 1) widthBank.exit (fun _ => 0)

def widthCheck :=
  link widthBankAdvance (drive widthComparison) (secondExit (advanceExit (C:=1)))
    (fun _ => (drive widthComparison).initial)

def widthCheckExit : Fin (widthBank.controls+2+6*Wide.size 128)→Bool :=
  secondExit (nodeExit intervalStop)

def widthCheckFlag : Fin (widthBank.controls+2+6*Wide.size 128)→Bool :=
  Sum.elim (fun _ => false) (intervalFlag (C:=128)) ∘ finSumFinEquiv.symm

def widthThen {r : ℕ} (K : Source r 2) :=
  link (singleChoice widthCheck 2) (pad (Nat.le_succ r) K) widthCheckExit
    (guardPC widthCheckFlag (fun _ => K.initial))

theorem checked_width_then_iff {N r : ℕ} (K : Source r 2) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hZero : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hState : Length.width (bankNumbers ws initN-1)<ws.length)
    (hPayload : Length.width (bankNumbers ws payloadLenCol)<ws.length) :
    let cap := b+1+128*ws.length
    let M := widthThen K
    let start := bankAt M.initial i b t
    ∃ u zs, Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,¬WidthTemporary k → bankNumbers zs k=bankNumbers ws k) ∧
      ((∃ as, BoundedTrace M x cap start as ∧ read (TwoTrack.step M x) start as=none) ↔
        (Length.width (bankNumbers ws initN-1)≤bankNumbers ws initW ∧
         bankNumbers ws initW≤Length.width (bankNumbers ws payloadLenCol)+1) ∧
         ∃ as, BoundedTrace K x cap (bankAt K.initial i (b+1) u) as ∧
           read (TwoTrack.step K x) (bankAt K.initial i (b+1) u) as=none) := by
  let cap := b+1+128*ws.length
  let A := widthBank
  let D := widthComparison
  let f : Fin A.controls → Fin 2 := fun _ => 0
  let g : Fin (A.controls+2) → Fin (6*Wide.size 128) := fun _ => (drive D).initial
  obtain ⟨tA,wA,as,pA,hDataA,hLenA,hLA,hRA,hLo,hHi,hKeep,hEA,hBA⟩ :=
    width_bank_first x i b t ws hl hRows hr hZero hn hState hPayload
  obtain ⟨hMove,hMoveB⟩ := fixed_advance_replay (C:=1) x i b 1 tA 0 (by decide)
  have hStay : resumeConfig f (bankAt pA i b tA)=advanceAt 0 i b tA := rfl
  have hMoveAll := linked_first_exit A.source (fixedAdvance 1) A.exit advanceExit f x
    (0 : Fin 1) hEA (hStay.symm ▸ hMove)
  obtain ⟨hMoveAllB,_⟩ := hEA.chain_bounded A.source (fixedAdvance 1) A.exit f x
    (0 : Fin 1) hBA (hStay.symm ▸ hMoveB.mono (show b+1≤cap by dsimp [cap]; omega))
  obtain ⟨cs,tC,wC,pC,_,hEC,hBC,hOK,hDataC,hLenC,hLC,hRC,hKeepC⟩ :=
    interval_bounded_first widthLo widthHi initW widthScratch (by decide) (by decide) (by decide)
      x i b tA wA hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hBC hRC
  have hEnter : resumeConfig g (mapConfig rightPC (advanceAt (Fin.last 1) i (b+1) tA))=
      driveStart D 0 i (b+1) tA := rfl
  have hE := linked_first_exit widthBankAdvance (drive D) (secondExit (advanceExit (C:=1)))
    (nodeExit intervalStop) g x (0 : Fin 1) hMoveAll (hEnter.symm ▸ hEC)
  obtain ⟨hB,_⟩ := hMoveAll.chain_bounded widthBankAdvance (drive D) (secondExit (advanceExit (C:=1)))
    g x (0 : Fin 1) hMoveAllB (hEnter.symm ▸ hBC)
  have hArgC := hKeep initW (by decide)
  change (intervalFlag pC=true ↔ bankNumbers wA widthLo≤bankNumbers wA initW ∧
    bankNumbers wA initW≤bankNumbers wA widthHi) at hOK
  rw [hLo,hHi,hArgC] at hOK
  have hFlag : widthCheckFlag (rightPC pC)=intervalFlag pC := by simp [widthCheckFlag,rightPC]
  let M := widthThen K
  let start := bankAt M.initial i b t
  have hCall := compiled_guarded_call_iff widthCheck K widthCheckExit widthCheckFlag
    (fun _ => K.initial) x hE hB
  have hExcept (k : Fin 128) (hk : ¬WidthTemporary k) : bankNumbers wC k=bankNumbers ws k :=
    (congrArg value (hKeepC k (fun h => hk (.inr (.inr (.inr (.inr h))))))).trans (hKeep k hk)
  refine ⟨tC,wC,hDataC,hLenC.trans hLenA,hLC,hRC,hExcept,?_⟩
  have he := (bounded_compile_from_iff M x cap start).symm.trans hCall
  simpa only [hFlag,hOK,bankAt] using he

end P13.Diagnostics.Indexed.PhysicalAdapter
