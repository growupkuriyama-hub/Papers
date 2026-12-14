import P13.PhysicalCounting.DiagnosticGrowRound

/-! Restore the missing first cell of the high payload after
exhausting original-row marking. The remainder of the bank, the
original counters and the two genuine delimiters are unchanged. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload value)

private theorem append_rows {C : ℕ} {t : ℕ→Symbol} {j : ℕ} {lo hi : List (Row C)}
    (hl : Rows t j lo) (hr : Rows t (j+C*lo.length) hi) : Rows t j (lo++hi) := by
  induction hl with
  | nil => simpa using hr
  | @cons j v ws hw hs ih =>
    refine .cons hw (ih ?_)
    have he : j+C+C*ws.length=j+C*(v::ws).length := by
      simp only [List.length_cons,Nat.mul_succ]
      omega
    rwa [he]

private theorem zero_rows {C : ℕ} (t : ℕ→Symbol) (j k : ℕ)
    (hZero : ∀ p,j≤p→p<j+C*k→t p=payload false) :
    Rows t j (List.replicate k (fun (_ : Fin C) => false)) := by
  induction k generalizing j with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ]
    have hc : C*(k+1)=C*k+C := Nat.mul_succ C k
    refine .cons (fun p => hZero _ (by omega) (by have := p.isLt; omega)) (ih (j+C) ?_)
    intro p hL hR
    exact hZero p (by omega) (by omega)

def restoreFence := link (writeCurrent (payload false)) (markerSweep false) writtenExit (fun _ => 0)

theorem unfence_first {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b extra : ℕ) (ws : List (Row C)) (t : ℕ→Symbol) (B : FencedBank b extra ws t) :
    let v := ws++List.replicate extra (fun _ => false)
    let u := put t (fencePos b ws) (payload false)
    ∃ as : List (Fin 1), as.length=C*ws.length+4 ∧
      FirstExit restoreFence x (secondExit sweepExit) (bankAt restoreFence.initial i (fencePos b ws) t)
        as (mapConfig rightPC (sweepAt 2 i b u)) ∧
      BoundedTrace restoreFence x (fenceCap b extra ws) (bankAt restoreFence.initial i (fencePos b ws) t) as ∧
      Rows u (b+1) v ∧ u b=marker ∧ u (b+1+C*v.length)=marker := by
  let f := fencePos b ws
  let top := fenceCap b extra ws
  let u := put t f (payload false)
  have hb : b<f := by dsimp [f,fencePos]; omega
  have hf : f<top := Nat.lt_add_of_pos_right B.nonemptyTail
  have hL : u b=marker := (if_neg (Nat.ne_of_lt hb)).trans B.left
  have hR : u top=marker := (if_neg (Ne.symm (Nat.ne_of_lt hf))).trans B.right
  have hOrig : Rows u (b+1) ws := B.original.congr (fun p _ h => if_neg (Nat.ne_of_lt h))
  have hZeros : ∀ p,f≤p→p<top→u p=payload false := by
    intro p hp hP
    by_cases h : p=f
    · simp [u,put,h]
    · exact (if_neg h).trans (B.zeroTail p (by omega) hP)
  have hOut := append_rows hOrig (zero_rows u f extra hZeros)
  obtain ⟨hW,hWB⟩ := write_current_first (payload false) x i f t
  obtain ⟨hE,hB⟩ := sweep_bank_left x i b (C*ws.length) u hL (fun p hp hP =>
    fun h => B.no_marker p hp (lt_trans (show p<f from hP) hf) ((if_neg (Nat.ne_of_lt hP)).symm.trans h))
  have hEntry : resumeConfig (fun (_ : Fin 2) => (0 : Fin 3)) (bankAt 1 i f u)=sweepAt 0 i f u := rfl
  have hExit := linked_first_exit (writeCurrent (payload false)) (markerSweep false)
    writtenExit sweepExit (fun _ => 0) x (0 : Fin 1) hW (hEntry.symm ▸ hE)
  obtain ⟨hSpace,_⟩ := hW.chain_bounded (writeCurrent (payload false)) (markerSweep false)
    writtenExit (fun _ => 0) x (0 : Fin 1) (hWB.mono hf.le) (hEntry.symm ▸ hB.mono hf.le)
  refine ⟨[0]++0::List.replicate (C*ws.length+2) 0,?_,hExit,hSpace,hOut,hL,?_⟩
  · simp
  · change u (b+1+C*(ws++List.replicate extra _).length)=marker
    rw [List.length_append,List.length_replicate,Nat.mul_add,←Nat.add_assoc]
    exact hR

theorem value_column_zero_extension {C : ℕ} (ws : List (Row C)) (col : Fin C) (k : ℕ) :
    value (column col (ws++List.replicate k (fun _ => false)))=value (column col ws) := by
  have hZero : value (List.replicate k false)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,value,ih]
  simp only [column,List.map_append,List.map_replicate]
  induction List.map (fun x => x col) ws with
  | nil => exact hZero
  | cons b bs ih => simp only [List.cons_append,value,ih]

end P13.Diagnostics.Indexed.PhysicalAdapter
