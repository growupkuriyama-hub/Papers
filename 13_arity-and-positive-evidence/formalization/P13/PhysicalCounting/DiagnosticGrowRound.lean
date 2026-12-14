import P13.PhysicalCounting.DiagnosticPlantFence
import P13.PhysicalLoopExit

/-! One round of the variable-width controller: scan, then, if a row
was newly marked, rewind and append the fixed number of high rows.
An exhausted scan is a distinct exit at the scratch fence. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

def fencePos {C : ℕ} (b : ℕ) (ws : List (Row C)) : ℕ := b+1+C*ws.length

def fenceCap {C : ℕ} (b extra : ℕ) (ws : List (Row C)) : ℕ := fencePos b ws+C*extra

structure FencedBank {C : ℕ} (b extra : ℕ) (ws : List (Row C)) (t : ℕ→Symbol) : Prop where
  original : Rows t (b+1) ws
  left : t b=marker
  fence : t (fencePos b ws)=blank
  right : t (fenceCap b extra ws)=marker
  zeroTail : ∀ z,fencePos b ws<z→z<fenceCap b extra ws→t z=payload false
  nonemptyTail : 0<C*extra

theorem FencedBank.no_marker {C b extra : ℕ} {ws : List (Row C)} {t : ℕ→Symbol}
    (h : FencedBank b extra ws t) (z : ℕ) (hz : b<z) (hCap : z<fenceCap b extra ws) :
    t z≠marker := by
  rcases lt_trichotomy z (fencePos b ws) with hm|hm|hm
  · exact rows_no_marker h.original z hz hm
  · rw [hm,h.fence]; decide
  · rw [h.zeroTail z hm hCap]; decide

def rowMarked {C : ℕ} (p : Fin (4+(C+1))) : Bool := p.val=2
def rowExhausted {C : ℕ} (p : Fin (4+(C+1))) : Bool := p.val=3

def growScan (C : ℕ) := link (fixedAdvance 1) (rowMarkProgram C) advanceExit (fun _ => 0)

def rewindPad (C k : ℕ) := link (markerSweep false) (alignedPadding C k)
  sweepExit (fun _ => (alignedPadding C k).initial)

def growRound (C k : ℕ) := link (growScan C) (rewindPad C k)
  (secondExit rowMarked) (fun _ => 0)

def growAgain (C k : ℕ) : Fin ((2+(4+(C+1)))+(3+((3+paddingControls C k)+3)))→Bool :=
  secondExit (secondExit (secondExit sweepExit))

def growStop (C k : ℕ) : Fin ((2+(4+(C+1)))+(3+((3+paddingControls C k)+3)))→Bool :=
  outcomeExit (secondExit rowExhausted) (fun _ => false)

def growLoop (C k : ℕ) := looping (growRound C k) (growAgain C k)

private theorem scan_outcomes (C : ℕ) :
    secondExit (q:=2) (rowMarkExit (C:=C))=
      fun p => secondExit (q:=2) (rowMarked (C:=C)) p || secondExit (q:=2) (rowExhausted (C:=C)) p := by
  funext p
  cases hp : finSumFinEquiv.symm p <;> simp [secondExit,hp,rowMarkExit,rowMarked,rowExhausted]

theorem grow_outcomes (C k : ℕ) :
    outcomeExit (q:=2+(4+(C+1))) (r:=3+((3+paddingControls C k)+3))
      (secondExit (q:=2) rowExhausted) (secondExit (q:=3) (secondExit sweepExit))=
        fun p => growAgain C k p || growStop C k p := by
  funext p
  cases hp : finSumFinEquiv.symm p <;> simp [growAgain,growStop,secondExit,outcomeExit,hp]

theorem scan_from_delimiter {C n : ℕ} (hc : 1<C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hRows : Rows t (b+1) ws)
    (hFence : t (fencePos b ws)=blank) :
    let tail := markResult (C:=C) i (b+1) (fencePos b ws) t (firstUntagged ⟨1,hc⟩ ws)
    ∃ as : List (Fin 1), as.length≤(C+2)*ws.length+3 ∧
      FirstExit (growScan C) x (fun p => secondExit rowMarked p || secondExit rowExhausted p)
        (bankAt (growScan C).initial i b t) as (mapConfig rightPC tail) ∧
      BoundedTrace (growScan C) x (fencePos b ws) (bankAt (growScan C).initial i b t) as := by
  let R := rowMarkProgram C
  let f := fun (_ : Fin 2) => R.initial
  obtain ⟨as,hT,hE,hB⟩ := scan_original_first hc x i (b+1) t ws hRows hFence
  obtain ⟨hL,hLB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  have he : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=bankAt R.initial i (b+1) t := rfl
  have hF := linked_first_exit (fixedAdvance 1) R advanceExit rowMarkExit f x (0 : Fin 1) hL (he.symm ▸ hE)
  obtain ⟨hFull,_⟩ := hL.chain_bounded (fixedAdvance 1) R advanceExit f x (0 : Fin 1)
    (hLB.mono (Nat.le_add_right ..)) (he.symm ▸ hB)
  rw [scan_outcomes] at hF
  refine ⟨List.replicate 1 0++0::as,?_,hF,hFull⟩
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

theorem grow_iteration_stop {C n : ℕ} (hc : 1<C) (x : Fin n→Bool) (i : Fin (n+2))
    (b extra k : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (B : FencedBank b extra ws t)
    (hNone : firstUntagged (⟨1,hc⟩ : Fin C) ws=none) :
    ∃ as : List (Fin 1), as.length≤(C+2)*ws.length+3 ∧
      FirstExit (growLoop C k) x (growStop C k) (bankAt (growLoop C k).initial i b t)
        as (mapConfig leftPC (mapConfig rightPC (bankAt 3 i (fencePos b ws) t))) ∧
      BoundedTrace (growLoop C k) x (fenceCap b extra ws) (bankAt (growLoop C k).initial i b t) as := by
  obtain ⟨as,hT,hE,hB⟩ := scan_from_delimiter hc x i b t ws B.original B.fence
  rw [hNone] at hE
  have hx : atExit (secondExit (q:=2) (rowExhausted (C:=C)))
      (mapConfig rightPC (bankAt 3 i (fencePos b ws) t))=true := by
    rw [exit_right_exact]
    simp [atExit,rowExhausted,bankAt]
    exact Nat.mod_eq_of_lt (by omega : 3<4+(C+1))
  obtain ⟨hR,hRB⟩ := outcome_left_replay (growScan C) (rewindPad C k) (secondExit rowMarked)
    (secondExit rowExhausted) (secondExit (secondExit sweepExit)) (fun _ => 0) x hE
    (hB.mono (Nat.le_add_right ..)) hx
  rw [grow_outcomes] at hR
  have hStop : atExit (growStop C k) (mapConfig leftPC
      (mapConfig rightPC (bankAt 3 i (fencePos b ws) t)))=true := by simpa only [growStop,outcome_left] using hx
  obtain ⟨he,hs⟩ := looping_finish (growRound C k) (growAgain C k) (growStop C k) x hR hRB hStop
  exact ⟨as,hT,he,hs⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
