import P13.PhysicalCounting.DiagnosticZeroRow

/-! Move the work head between two true delimiters, keeping the input
head and every tape cell unchanged. An interior scratch symbol distinct
from the delimiter does not stop the sweep. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

def markerSweep (right : Bool) : Source 3 1 where
  initial := 0
  action p _ v _ :=
    if p=0 then .next 1 v .stay (if right then .right else .left)
    else if p=1 then
      if v=marker then .next 2 v .stay .stay
      else .next 1 v .stay (if right then .right else .left)
    else .next 2 v .stay .stay

def sweepExit (p : Fin 3) : Bool := p=2

def sweepAt {n : ℕ} (p : Fin 3) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) :
    Config 3 n := some (some (p,i,j,t))

private theorem sweep_done_step {n : ℕ} (right : Bool) (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t j=marker) :
    TwoTrack.step (markerSweep right) x (sweepAt 1 i j t) 0=sweepAt 2 i j t := by
  simp [TwoTrack.step,markerSweep,sweepAt,h,move,moveNat,show put t j marker=t by
    rw [←h]; exact Counter.put_same _ _]

private theorem sweep_right_more {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t j≠marker) :
    TwoTrack.step (markerSweep true) x (sweepAt 1 i j t) 0=sweepAt 1 i (j+1) t := by
  simp [TwoTrack.step,markerSweep,sweepAt,h,move,moveNat,Counter.put_same]

private theorem sweep_left_more {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t (j+1)≠marker) :
    TwoTrack.step (markerSweep false) x (sweepAt 1 i (j+1) t) 0=sweepAt 1 i j t := by
  simp [TwoTrack.step,markerSweep,sweepAt,h,move,moveNat,Counter.put_same]

private theorem sweep_right_scan {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j k : ℕ) (t : ℕ→Symbol) (hr : t (j+k)=marker)
    (hm : ∀ p,j≤p→p<j+k→t p≠marker) :
    FirstExit (markerSweep true) x sweepExit (sweepAt 1 i j t) (List.replicate (k+1) 0)
      (sweepAt 2 i (j+k) t) ∧
    BoundedTrace (markerSweep true) x (j+k) (sweepAt 1 i j t) (List.replicate (k+1) 0) := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero] at hr ⊢
    change FirstExit _ _ _ _ [0] _ ∧ BoundedTrace _ _ _ _ [0]
    refine ⟨.more (by rfl) ?_,.cons le_rfl ?_⟩
    · rw [sweep_done_step _ x i j t hr]
      exact .done (by rfl)
    · rw [sweep_done_step _ x i j t hr]
      exact .nil le_rfl
  | succ k ih =>
    have he : j+1+k=j+(k+1) := by omega
    obtain ⟨hE,hB⟩ := ih (j+1) (by rwa [he]) (fun p a b => hm p (by omega) (by omega))
    rw [he] at hE hB
    rw [List.replicate_succ]
    have hStep := sweep_right_more x i j t (hm j le_rfl (by omega))
    refine ⟨.more (by rfl) ?_,.cons (by change j≤j+(k+1); omega) ?_⟩ <;>
      rw [hStep]
    · exact hE
    · exact hB

private theorem sweep_left_scan {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j k : ℕ) (t : ℕ→Symbol) (hl : t j=marker)
    (hm : ∀ p,j<p→p≤j+k→t p≠marker) :
    FirstExit (markerSweep false) x sweepExit (sweepAt 1 i (j+k) t) (List.replicate (k+1) 0)
      (sweepAt 2 i j t) ∧
    BoundedTrace (markerSweep false) x (j+k) (sweepAt 1 i (j+k) t) (List.replicate (k+1) 0) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    change FirstExit _ _ _ _ [0] _ ∧ BoundedTrace _ _ _ _ [0]
    refine ⟨.more (by rfl) ?_,.cons le_rfl ?_⟩
    · rw [sweep_done_step _ x i j t hl]
      exact .done (by rfl)
    · rw [sweep_done_step _ x i j t hl]
      exact .nil le_rfl
  | succ k ih =>
    obtain ⟨hE,hB⟩ := ih (fun p hp h => hm p hp (by omega))
    have hStep := sweep_left_more x i (j+k) t (hm _ (by omega : j<(j+k)+1) le_rfl)
    rw [List.replicate_succ]
    refine ⟨.more (by rfl) ?_,.cons le_rfl ?_⟩ <;>
      rw [show j+(k+1)=j+k+1 by omega,hStep]
    · exact hE
    · exact hB.mono (Nat.le_succ _)

theorem sweep_bank_right {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b k : ℕ) (t : ℕ→Symbol) (hr : t (b+1+k)=marker)
    (hm : ∀ p,b<p→p<b+1+k→t p≠marker) :
    FirstExit (markerSweep true) x sweepExit (sweepAt 0 i b t) (List.replicate (k+2) 0)
      (sweepAt 2 i (b+1+k) t) ∧
    BoundedTrace (markerSweep true) x (b+1+k) (sweepAt 0 i b t) (List.replicate (k+2) 0) := by
  have H := sweep_right_scan x i (b+1) k t hr fun p h₁ h₂ => hm p (by omega) h₂
  have hS : TwoTrack.step (markerSweep true) x (sweepAt 0 i b t) 0=sweepAt 1 i (b+1) t := by
    simp [TwoTrack.step,markerSweep,sweepAt,move,moveNat,Counter.put_same]
  rw [List.replicate_succ]
  refine ⟨.more (by rfl) ?_,.cons (by change b≤b+1+k; omega) ?_⟩ <;>
    rw [hS]
  · exact H.1
  · exact H.2

theorem sweep_bank_left {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b k : ℕ) (t : ℕ→Symbol) (hl : t b=marker)
    (hm : ∀ p,b<p→p<b+1+k→t p≠marker) :
    FirstExit (markerSweep false) x sweepExit (sweepAt 0 i (b+1+k) t) (List.replicate (k+2) 0)
      (sweepAt 2 i b t) ∧
    BoundedTrace (markerSweep false) x (b+1+k) (sweepAt 0 i (b+1+k) t) (List.replicate (k+2) 0) := by
  have H := sweep_left_scan x i b k t hl fun p h₁ h₂ => hm p h₁ (by omega)
  have hS : TwoTrack.step (markerSweep false) x (sweepAt 0 i (b+1+k) t) 0=sweepAt 1 i (b+k) t := by
    have e : b+1+k=b+k+1 := by omega
    rw [e]
    simp [TwoTrack.step,markerSweep,sweepAt,move,moveNat,Counter.put_same]
  rw [List.replicate_succ]
  refine ⟨.more (by rfl) ?_,.cons le_rfl ?_⟩ <;> rw [hS]
  · exact H.1
  · exact H.2.mono (by omega)

theorem rows_no_marker {C b : ℕ} {t : ℕ→Symbol} {ws : List (Row C)} (h : Rows t (b+1) ws) :
    ∀ p,b<p→p<b+1+C*ws.length→t p≠marker := by
  intro p hp hP
  obtain ⟨v,hv⟩ := h.payload_at p (by omega) hP
  rw [hv]
  cases v <;> decide

end P13.Diagnostics.Indexed.PhysicalAdapter
