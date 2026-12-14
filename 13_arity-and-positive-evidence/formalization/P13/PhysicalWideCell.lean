import P13.PhysicalComputedCell

/-! A full table-cell call in selected columns of an arbitrary
wider bank. Registers holding decoded vertices and a caller's
counters need not be copied out of the bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev WideCellProductSize (C : ℕ) := 3*Wide.size C
abbrev WideIndexedCellSize (C : ℕ) := WideCellProductSize C+(WideCellProductSize C+CellLookupSize C)

def wideCellRegisters {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Fin 4↪Fin C :=
  cellRegisters.trans e

def wideCellInner {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Driver C 3 1 :=
  multiplyAdd (e 0) (e 1) (e 2) (e 3)

def wideCellOuter {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Driver C 3 1 :=
  multiplyAdd (e 0) (e 4) (e 5) (e 3)

def wideCellTail {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Source (WideCellProductSize C+CellLookupSize C) 1 :=
  link (drive (wideCellOuter e)) (cellLookup (wideCellRegisters e) (e 0) (e 3) (e 6)) (nodeExit multiplyDone)
    (fun _ => (cellLookup (wideCellRegisters e) (e 0) (e 3) (e 6)).initial)

def wideIndexedCell {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Source (WideIndexedCellSize C) 1 :=
  link (drive (wideCellInner e)) (wideCellTail e) (nodeExit multiplyDone) (fun _ => (wideCellTail e).initial)

def wideIndexedCellExit {C : ℕ} : Fin (WideIndexedCellSize C)→Bool :=
  secondExit (secondExit cellLookupExit)

private theorem wideCell_ne {C : ℕ} (e : Fin CellWorkSize↪Fin C) (r s : Fin CellWorkSize)
    (h : r≠s) : e r≠e s := fun he => h (e.injective he)

private theorem outside_cell_registers {C : ℕ} (e : Fin CellWorkSize↪Fin C) (r : Fin C)
    (h : r∉Set.range e) : r∉Set.range (wideCellRegisters e) :=
  fun ⟨k,hk⟩ => h ⟨cellRegisters k,hk⟩

private theorem wide_cell_multiply_first {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (counter stride : Fin CellWorkSize)
    (hZC : e 0≠e counter) (hC : e counter≠e 3) (hSC : e stride≠e counter) (hS : e stride≠e 3)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column (e 0) ws)=0)
    (hFit : value (column (e 3) ws)+value (column (e counter) ws)*value (column (e stride) ws)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := multiplyAdd (e 0) (e counter) (e stride) (e 3)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(2*value (column (e counter) ws)+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit multiplyDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 2 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column (e 3) out)=value (column (e 3) ws)+value (column (e counter) ws)*value (column (e stride) ws) ∧
      (∀ p,p≠e counter→p≠e 3→column p out=column p ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨out,hRun,hValue,hKeep⟩ := multiplyAdd_until (e 0) (e counter) (e stride) (e 3) hZC (wideCell_ne e 0 3 (by decide)) hC hSC hS
    x i ws _ rfl hZero hFit
  obtain ⟨as,u,hTime,hBound,hExit,hRows,hFrame⟩ := hRun.replay b t hl hw hr
  rw [List.length_replicate] at hTime
  change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
  exact ⟨as,u,out,hTime,hBound,hExit,hRows,hRun.live.width,hValue,hKeep,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩

theorem wide_indexed_prefix_first {C N n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (table : DensePrefix x w d) (p : Fin n) (a : Fin m) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 1) ws)=a.val) (hW : value (column (e 2) ws)=w) (hAddr : value (column (e 3) ws)=1)
    (hP : value (column (e 4) ws)=p.val) (hStride : value (column (e 5) ws)=m*w)
    (hOne : value (column (e 7) ws)=1) (hAcc : value (column (e 8) ws)=0) (hFit : w<ws.length)
    (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := 4*(C*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let start := mapConfig leftPC (driveStart (wideCellInner e) 0 i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤(2*a.val+1)*W+1+((2*p.val+1)*W+1+
        (4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W)) ∧
      BoundedTrace (wideIndexedCell e) x cap start as ∧
      FirstExit (wideIndexedCell e) x wideIndexedCellExit start as
        (mapConfig rightPC (mapConfig rightPC
          (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver (wideCellRegisters e) blockDriver) 3 j (b+1) u))))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 8) out)=(d p a).val ∧
      (∀ r,r≠e 1 → r≠e 3 → r≠e 4 → r≠e 6 → r∉Set.range (wideCellRegisters e) → column r out=column r ws) ∧
      column (e 0) out=column (e 0) ws ∧ u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  let pos := (p.val*m+a.val)*w
  have hend : pos+w≤n*(m*w) := transition_cell_end p a
  have hp : 1+a.val*w≤pos+1 := by
    dsimp [pos]
    rw [Nat.add_mul]
    omega
  have hPos : pos+1<2^ws.length := by omega
  obtain ⟨as,t₁,u₁,hTime₁,hT₁,hE₁,hRows₁,hL₁,hValue₁,hKeep₁,hLeft₁,hRight₁⟩ :=
    wide_cell_multiply_first e 1 2 (wideCell_ne e 0 1 (by decide)) (wideCell_ne e 1 3 (by decide))
      (wideCell_ne e 2 1 (by decide)) (wideCell_ne e 2 3 (by decide))
      x i b t ws hZ (by rw [hAddr,hA,hW]; exact hp.trans_lt hPos) hl hw hr
  rw [hAddr,hA,hW] at hValue₁
  have hK₁ (j : Fin C) (h₁ : j≠e 1) (h₃ : j≠e 3) :
      value (column j u₁)=value (column j ws) := congrArg value (hKeep₁ j h₁ h₃)
  have hRight₁' : t₁ (b+1+C*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  have hCombine : 1+a.val*w+p.val*(m*w)=pos+1 := by dsimp [pos]; ring
  obtain ⟨bs,t₂,u₂,hTime₂,hT₂,hE₂,hRows₂,hL₂,hValue₂,hKeep₂,hLeft₂,hRight₂⟩ :=
    wide_cell_multiply_first e 4 5 (wideCell_ne e 0 4 (by decide)) (wideCell_ne e 4 3 (by decide))
      (wideCell_ne e 5 4 (by decide)) (wideCell_ne e 5 3 (by decide))
      x i b t₁ u₁ (by rw [hK₁ (e 0) (wideCell_ne e 0 1 (by decide)) (wideCell_ne e 0 3 (by decide)),hZ])
      (by rw [hValue₁,hK₁ (e 4) (wideCell_ne e 4 1 (by decide)) (wideCell_ne e 4 3 (by decide)),hK₁ (e 5) (wideCell_ne e 5 1 (by decide)) (wideCell_ne e 5 3 (by decide)),
              hP,hStride,hCombine,hL₁]; exact hPos) hLeft₁ hRows₁ hRight₁'
  rw [hValue₁,hK₁ (e 4) (wideCell_ne e 4 1 (by decide)) (wideCell_ne e 4 3 (by decide)),hK₁ (e 5) (wideCell_ne e 5 1 (by decide)) (wideCell_ne e 5 3 (by decide)),hP,hStride,hCombine] at hValue₂
  have hWhole : u₂.length=ws.length := hL₂.trans hL₁
  have hRight₂' : t₂ (b+1+C*u₂.length)=marker := by rw [hL₂]; exact hRight₂
  have hKeep (j : Fin C) (h₁ : j≠e 1) (h₃ : j≠e 3) (h₄ : j≠e 4) : column j u₂=column j ws :=
    (hKeep₂ j h₄ h₃).trans (hKeep₁ j h₁ h₃)
  have hAt (j : Fin C) (h₁ : j≠e 1) (h₃ : j≠e 3) (h₄ : j≠e 4) :
      value (column j u₂)=value (column j ws) := congrArg value (hKeep j h₁ h₃ h₄)
  obtain ⟨cs,u,out,j,hTime₃,hT₃,hE₃,hRows₃,hL₃,hResult,hSaved,hZeroLive,hLeftOut,hRightOut,hJ⟩ :=
    physical_prefix_cell_lookup_first (wideCellRegisters e) (e 0) (e 3) (e 6)
      (wideCell_ne e 0 6 (by decide)) (fun p => wideCell_ne e 6 (cellRegisters p) ((by decide : ∀ j : Fin 4, (6 : Fin CellWorkSize)≠cellRegisters j) p)) h d x table p a i b t₂ u₂
      ((hAt (e 0) (wideCell_ne e 0 1 (by decide)) (wideCell_ne e 0 3 (by decide)) (wideCell_ne e 0 4 (by decide))).trans hZ) hValue₂
      ((hAt (e 0) (wideCell_ne e 0 1 (by decide)) (wideCell_ne e 0 3 (by decide)) (wideCell_ne e 0 4 (by decide))).trans hZ)
      ((hAt (e 2) (wideCell_ne e 2 1 (by decide)) (wideCell_ne e 2 3 (by decide)) (wideCell_ne e 2 4 (by decide))).trans hW)
      ((hAt (e 7) (wideCell_ne e 7 1 (by decide)) (wideCell_ne e 7 3 (by decide)) (wideCell_ne e 7 4 (by decide))).trans hOne)
      ((hAt (e 8) (wideCell_ne e 8 1 (by decide)) (wideCell_ne e 8 3 (by decide)) (wideCell_ne e 8 4 (by decide))).trans hAcc)
      (hWhole.symm ▸ hFit) hLeft₂ hRows₂ hRight₂'
  rw [hA] at hTime₁
  rw [hK₁ (e 4) (wideCell_ne e 4 1 (by decide)) (wideCell_ne e 4 3 (by decide)),hP,hL₁] at hTime₂
  rw [hWhole] at hTime₃ hT₃ hRightOut
  rw [hL₁] at hT₂
  let up₂ := fun (_ : Fin (WideCellProductSize C)) => (cellLookup (wideCellRegisters e) (e 0) (e 3) (e 6)).initial
  have hUp₂ : resumeConfig up₂ (driveStart (wideCellOuter e) 2 i (b+1) t₂)=
      mapConfig leftPC (lookupStart (e 3) i (b+1) t₂) := rfl
  obtain ⟨hTail,_⟩ := hE₂.chain_bounded (drive (wideCellOuter e)) (cellLookup (wideCellRegisters e) (e 0) (e 3) (e 6))
    (nodeExit multiplyDone) up₂ x (0 : Fin 1) hT₂ (hUp₂.symm ▸ hT₃)
  have hTailE := linked_first_exit (drive (wideCellOuter e)) (cellLookup (wideCellRegisters e) (e 0) (e 3) (e 6))
    (nodeExit multiplyDone) cellLookupExit up₂ x (0 : Fin 1) hE₂ (hUp₂.symm ▸ hE₃)
  let up₁ := fun (_ : Fin (WideCellProductSize C)) => (wideCellTail e).initial
  have hUp₁ : resumeConfig up₁ (driveStart (wideCellInner e) 2 i (b+1) t₁)=
      mapConfig leftPC (driveStart (wideCellOuter e) 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hE₁.chain_bounded (drive (wideCellInner e)) (wideCellTail e) (nodeExit multiplyDone)
    up₁ x (0 : Fin 1) hT₁ (hUp₁.symm ▸ hTail)
  have hAllE := linked_first_exit (drive (wideCellInner e)) (wideCellTail e) (nodeExit multiplyDone)
    (secondExit cellLookupExit) up₁ x (0 : Fin 1) hE₁ (hUp₁.symm ▸ hTailE)
  refine ⟨as++0::(bs++0::cs),u,out,j,?_,hAll,hAllE,hRows₃,hL₃.trans hWhole,hResult,
    fun r h₁ h₃ h₄ h₆ hR => (hSaved r h₆ hR).trans (hKeep r h₁ h₃ h₄),
    hZeroLive.trans (hKeep (e 0) (wideCell_ne e 0 1 (by decide)) (wideCell_ne e 0 3 (by decide)) (wideCell_ne e 0 4 (by decide))),hLeftOut,hRightOut,hJ⟩
  simp only [List.length_append,List.length_cons]
  omega

theorem wide_indexed_cell_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 1) ws)=a.val) (hW : value (column (e 2) ws)=w) (hAddr : value (column (e 3) ws)=1)
    (hP : value (column (e 4) ws)=p.val) (hStride : value (column (e 5) ws)=m*w)
    (hOne : value (column (e 7) ws)=1) (hAcc : value (column (e 8) ws)=0) (hFit : w<ws.length)
    (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := 4*(C*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+C*ws.length
    let start := mapConfig leftPC (driveStart (wideCellInner e) 0 i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤(2*a.val+1)*W+1+((2*p.val+1)*W+1+
        (4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W)) ∧
      BoundedTrace (wideIndexedCell e) (raw h d) cap start as ∧
      FirstExit (wideIndexedCell e) (raw h d) wideIndexedCellExit start as
        (mapConfig rightPC (mapConfig rightPC
          (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver (wideCellRegisters e) blockDriver) 3 j (b+1) u))))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 8) out)=(d p a).val ∧
      (∀ r,r≠e 1 → r≠e 3 → r≠e 4 → r≠e 6 → r∉Set.range (wideCellRegisters e) → column r out=column r ws) ∧
      column (e 0) out=column (e 0) ws ∧ u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  exact wide_indexed_prefix_first e h d (raw h d) (raw_dense_prefix h d) p a i b t ws
    hWpos hZ hA hW hAddr hP hStride hOne hAcc hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
