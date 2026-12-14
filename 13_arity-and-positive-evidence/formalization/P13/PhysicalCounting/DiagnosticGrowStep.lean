import P13.PhysicalCounting.DiagnosticGrowRound

/-! On a marked-row return, the exact physical rewind/pad positively
restarts the loop. The fence, original count and suffix shape are
retained and the original scratch measure decreases. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker payload)

theorem grow_round_marked {C n : ℕ} (hc : 1<C) (x : Fin n→Bool) (i : Fin (n+2))
    (b extra k : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (B : FencedBank b extra ws t)
    (r : ℕ) (hSome : firstUntagged (⟨1,hc⟩ : Fin C) ws=some r) :
    let orig := markOne (⟨1,hc⟩ : Fin C) ws
    let budget := (C+2)*ws.length+3 + (C*r+1+2) +
      (C*ws.length+C*extra)+(C*ws.length+C*extra+C*k)+k*(C+2)+8
    ∃ (u : ℕ→Symbol) (as : List (Fin 1)), as.length≤budget ∧
      FirstExit (growRound C k) x (fun p => growAgain C k p || growStop C k p)
        (bankAt (growRound C k).initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i b u)))) ∧
      BoundedTrace (growRound C k) x (fenceCap b (extra+k) orig)
        (bankAt (growRound C k).initial i b t) as ∧ FencedBank b (extra+k) orig u := by
  let tag : Fin C := ⟨1,hc⟩
  let orig := markOne tag ws
  let f := fencePos b ws
  let cell := b+1+C*r+1
  let t' := put t cell (payload true)
  let old := fenceCap b extra ws
  let cells := C*ws.length+C*extra
  let top := old+C*k
  let M := growScan C
  let R := alignedPadding C k
  let N := rewindPad C k
  let sf := secondExit (q:=2) (rowMarked (C:=C))
  let sg := secondExit (q:=2) (rowExhausted (C:=C))
  let nk := secondExit (q:=3) (secondExit (q:=3+paddingControls C k) sweepExit)
  have hLen := mark_one_length tag ws
  have hF : fencePos b orig=f := by dsimp [f,fencePos,orig]; rw [hLen]
  have hTop : fenceCap b (extra+k) orig=top := by
    change fencePos b orig+C*(extra+k)=top
    rw [hF,Nat.mul_add]
    dsimp [top,old,fenceCap]
    omega
  have hCell : b<cell := by dsimp [cell]; omega
  have hCellF : cell<f := by
    have he := first_untagged_lt tag ws r hSome
    have hm := Nat.mul_le_mul_left C (Nat.succ_le_of_lt he)
    rw [Nat.mul_succ] at hm
    dsimp [cell,f,fencePos]
    omega
  have hOld : f<old := by
    exact Nat.lt_add_of_pos_right B.nonemptyTail
  have hKeepCell (z : ℕ) (h : z≠cell) : t' z=t z := if_neg h
  have htL : t' b=marker := (hKeepCell b (by omega)).trans B.left
  have htR : t' old=marker := (hKeepCell old (by omega)).trans B.right
  have htNo (z : ℕ) (h₁ : b<z) (h₂ : z<old) : t' z≠marker := by
    by_cases e : z=cell
    · subst z
      simp [t',put,payload,marker]
    · rw [hKeepCell z e]
      exact B.no_marker z h₁ h₂
  obtain ⟨as,hAS,hScan,hSB⟩ := scan_from_delimiter hc x i b t ws B.original B.fence
  rw [hSome] at hScan
  let returned := mapConfig (rightPC (q:=2)) (bankAt (q:=4+(C+1)) 2 i cell t')
  have hSelected : atExit sf returned=true := by
    change atExit (secondExit (q:=2) (rowMarked (C:=C)))
        (mapConfig rightPC (bankAt 2 i cell t'))=true
    rw [exit_right_exact]
    simp [atExit,rowMarked,bankAt]
    exact Nat.mod_eq_of_lt (by omega : 2<4+(C+1))
  have hNotStop : atExit sg returned=false := by
    change atExit (secondExit (q:=2) (rowExhausted (C:=C)))
        (mapConfig rightPC (bankAt 2 i cell t'))=false
    rw [exit_right_exact]
    simp [atExit,rowExhausted,bankAt]
    change ¬2%(4+(C+1))=3
    rw [Nat.mod_eq_of_lt (by omega : 2<4+(C+1))]
    decide
  obtain ⟨hRew,hRewB⟩ := sweep_bank_left x i b (C*r+1) t' htL (fun z h₁ h₂ => htNo z h₁ (by dsimp [cell] at *; omega))
  have hCellCap : cell≤top := by dsimp [top]; omega
  have hCells : b+1+cells=old := by dsimp [cells,old,fenceCap,fencePos]; omega
  obtain ⟨u,bs,hBLen,hPad,hPadB,hNewMark,hNewZero,hNewKeep⟩ :=
    fenced_pad_aligned (C:=C) x i b k cells t' htL (by rwa [hCells])
      (fun z h₁ h₂ => htNo z h₁ (by rwa [←hCells]))
  rw [hCells] at hPadB hNewMark hNewZero hNewKeep
  have hPadEntry : resumeConfig (fun (_ : Fin 3) => R.initial) (sweepAt 2 i b t')=
      bankAt R.initial i b t' := rfl
  have hPadFull := linked_first_exit (markerSweep false) R sweepExit (secondExit sweepExit)
    (fun _ => R.initial) x (0 : Fin 1) hRew (hPadEntry.symm ▸ hPad)
  obtain ⟨hPadFullB,_⟩ := hRew.chain_bounded (markerSweep false) R sweepExit
    (fun _ => R.initial) x (0 : Fin 1) (hRewB.mono hCellCap) (hPadEntry.symm ▸ hPadB)
  have hMarkEntry : resumeConfig (fun (_ : Fin (2+(4+(C+1)))) => (0 : Fin (3+((3+paddingControls C k)+3)))) returned=
      mapConfig leftPC (sweepAt 0 i cell t') := rfl
  obtain ⟨hFull,hFullB⟩ := outcome_link_replay M N sf sg nk (fun _ => 0) x (0 : Fin 1)
    hScan (hSB.mono (by change f≤top; dsimp [top]; omega)) hSelected hNotStop
    (hMarkEntry.symm ▸ hPadFull) (hMarkEntry.symm ▸ hPadFullB)
  rw [grow_outcomes] at hFull
  refine ⟨u,_,?_,hFull,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_replicate,hBLen]
    dsimp [cells]
    omega
  · rwa [hTop]
  · have hRows := mark_one_rows hc t ws (b+1) r B.original hSome
    have hu (z : ℕ) (hz : z<old) : u z=t' z := hNewKeep z (.inl hz)
    refine ⟨hRows.congr (fun z _ h => hu z (by change z<fencePos b orig at h; rw [hF] at h; omega)),
      (hu b (by dsimp [f,fencePos] at *; omega)).trans htL,?_,?_,?_,?_⟩
    · rw [hF,hu f hOld,hKeepCell f (by omega)]
      exact B.fence
    · rwa [hTop]
    · intro z hp hq
      rw [hF] at hp
      rw [hTop] at hq
      by_cases hz : z<old
      · rw [hu z hz,hKeepCell z (by omega)]
        exact B.zeroTail z hp hz
      · exact hNewZero z (by omega) hq
    · exact B.nonemptyTail.trans_le (Nat.mul_le_mul_left C (Nat.le_add_right ..))

end P13.Diagnostics.Indexed.PhysicalAdapter
