import P13.PhysicalCounting.DiagnosticFixedPadding

/-! During variable-width initialization one original-row fence is
not a payload cell. The fixed padding must preserve that cell too.
This stronger replay theorem assumes only a right delimiter, not a
well-formed payload throughout the existing bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.Counter (marker payload)

abbrev Tape (n : ℕ) := Fin (n+2)

theorem padding_preserves_prefix {C n : ℕ} (x : Fin n→Bool) (i : Tape n) (j k : ℕ)
    (t : ℕ→Symbol) (hr : t j=marker) :
    let top := j+C*k
    let start := bankAt (paddingProgram C k).initial i j t
    ∃ (p : Fin (paddingControls C k)) (u : ℕ→Symbol) (as : List (Fin 1)),
      as.length=k*(C+2) ∧
      FirstExit (paddingProgram C k) x (paddingExit C k) start as (bankAt p i top u) ∧
      BoundedTrace (paddingProgram C k) x top start as ∧
      u top=marker ∧ (∀ v,j≤v→v<top→u v=payload false) ∧
      (∀ v,v<j ∨ top<v→u v=t v) := by
  induction k generalizing j t with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_mul]
    exact ⟨(paddingProgram C 0).initial,t,[],by simp,.done rfl,.nil le_rfl,hr,by omega,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,hE,hB,hR,hZeros,hFrame⟩ := row_emission x i j C t (0 : Fin (C+2)) (by simp)
    obtain ⟨p,v,as,hT,hTExit,hTBound,hRight,hZeros',hKeep⟩ := ih (j+C) u hR
    let P := paddingProgram C k
    let f := fun (_ : Fin (C+2)) => P.initial
    have same : resumeConfig f (appendRowAt (Fin.last (C+1)) i (j+C) u)=
      bankAt P.initial i (j+C) u := rfl
    have hCap : j+C≤j+C+C*k := Nat.le_add_right _ _
    have hLink := linked_first_exit (appendRowProgram C) P appendRowExit (paddingExit C k) f x
      (0 : Fin 1) hE (same.symm ▸ hTExit)
    obtain ⟨hTrace,_⟩ := hE.chain_bounded (appendRowProgram C) P appendRowExit f x
      (0 : Fin 1) (hB.mono hCap) (same.symm ▸ hTBound)
    have hTop : j+C+C*k=j+C*(k+1) := by rw [Nat.mul_succ]; omega
    rw [hTop] at hLink hTrace hRight hZeros' hKeep
    refine ⟨rightPC p,v,List.replicate (C+1) 0++0::as,?_,hLink,hTrace,hRight,?_,?_⟩
    · rw [List.length_append,List.length_replicate,List.length_cons,hT,Nat.succ_mul]
      omega
    · intro z hz hL
      by_cases hm : z<j+C
      · exact (hKeep z (.inl hm)).trans (hZeros z hz hm)
      · exact hZeros' z (by omega) hL
    · intro z hz
      exact (hKeep z (by omega)).trans (hFrame z (by omega))

theorem fenced_pad_aligned {C n : ℕ} (x : Fin n→Bool) (i : Tape n)
    (b k cells : ℕ) (t : ℕ→Symbol) (hl : t b=marker) (hr : t (b+1+cells)=marker)
    (hNo : ∀ v,b<v→v<b+1+cells→t v≠marker) :
    let j := b+1+cells
    let top := j+C*k
    ∃ (u : ℕ→Symbol) (as : List (Fin 1)),
      as.length=cells+(cells+C*k)+k*(C+2)+6 ∧
      FirstExit (alignedPadding C k) x (secondExit sweepExit)
        (bankAt (alignedPadding C k).initial i b t) as (mapConfig rightPC (sweepAt 2 i b u)) ∧
      BoundedTrace (alignedPadding C k) x top (bankAt (alignedPadding C k).initial i b t) as ∧
      u top=marker ∧ (∀ v,j≤v→v<top→u v=payload false) ∧ (∀ v,v<j ∨ top<v→u v=t v) := by
  let j := b+1+cells
  let top := j+C*k
  let P := paddingProgram C k
  let f := fun (_ : Fin 3) => P.initial
  let S := rightPadding C k
  let es := secondExit (q:=3) (paddingExit C k)
  let g := fun (_ : Fin (3+paddingControls C k)) => (0 : Fin 3)
  obtain ⟨hRE,hRB⟩ := sweep_bank_right x i b cells t hr hNo
  obtain ⟨p,u,as,hLen,hPE,hPB,hMark,hZero,hKeep⟩ := padding_preserves_prefix (C:=C) x i j k t hr
  have hL : u b=marker := (hKeep b (.inl (by dsimp [j]; omega))).trans hl
  have hNo' (v : ℕ) (hv : b<v) (hV : v<b+1+(cells+C*k)) : u v≠marker := by
    by_cases hJ : v<j
    · exact fun h => hNo v hv hJ ((hKeep v (.inl hJ)).symm.trans h)
    · rw [hZero v (by omega) (by dsimp [top,j]; omega)]
      decide
  obtain ⟨hLE,hLB⟩ := sweep_bank_left x i b (cells+C*k) u hL hNo'
  have hEq : b+1+(cells+C*k)=top := by dsimp [top,j]; omega
  rw [hEq] at hLE hLB
  have hResume : resumeConfig f (sweepAt 2 i j t)=bankAt P.initial i j t := rfl
  have hResume' : resumeConfig g (mapConfig rightPC (bankAt p i top u))=sweepAt 0 i top u := rfl
  have hRight := linked_first_exit (markerSweep true) P sweepExit (paddingExit C k) f x
    (0 : Fin 1) hRE (hResume.symm ▸ hPE)
  obtain ⟨hB,_⟩ := hRE.chain_bounded (markerSweep true) P sweepExit f x
    (0 : Fin 1) (hRB.mono (Nat.le_add_right _ _ : j≤top)) (hResume.symm ▸ hPB)
  have hFull := linked_first_exit S (markerSweep false) es sweepExit g x
    (0 : Fin 1) hRight (hResume'.symm ▸ hLE)
  obtain ⟨hFullB,_⟩ := hRight.chain_bounded S (markerSweep false) es g x
    (0 : Fin 1) hB (hResume'.symm ▸ hLB)
  refine ⟨u,(List.replicate (cells+2) 0++0::as)++0::List.replicate (cells+C*k+2) 0,
    ?_,hFull,hFullB,hMark,hZero,hKeep⟩
  simp only [List.length_append,List.length_replicate,List.length_cons,hLen]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
