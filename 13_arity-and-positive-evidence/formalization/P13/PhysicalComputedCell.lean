import P13.PhysicalCellLookup
import P13.PhysicalTableRead.TwoTrackMultiplyAdd
import Mathlib.Tactic.Ring

/-! A complete transition-table cell query from numerical state and
letter registers. The machine computes both parts of the row-major
address, seeks that actual input cell, and streams its full width.
The source table itself never resides on the work tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev CellWorkSize := 16
abbrev CellProductSize := 3*Wide.size CellWorkSize
abbrev IndexedCellSize := CellProductSize+(CellProductSize+CellLookupSize CellWorkSize)

def cellRegisters : Fin 4↪Fin CellWorkSize := ⟨![0,2,7,8],by decide⟩
def cellInner : Driver CellWorkSize 3 1 := multiplyAdd 0 1 2 3
def cellOuter : Driver CellWorkSize 3 1 := multiplyAdd 0 4 5 3

def cellProductTail : Source (CellProductSize+CellLookupSize CellWorkSize) 1 :=
  link (drive cellOuter) (cellLookup cellRegisters 0 3 6) (nodeExit multiplyDone)
    (fun _ => (cellLookup cellRegisters 0 3 6).initial)

def indexedCell : Source IndexedCellSize 1 :=
  link (drive cellInner) cellProductTail (nodeExit multiplyDone) (fun _ => cellProductTail.initial)

def indexedCellExit : Fin IndexedCellSize→Bool := secondExit (secondExit cellLookupExit)

private theorem cell_multiply_first {n : ℕ} (counter stride : Fin CellWorkSize)
    (hZC : (0 : Fin CellWorkSize)≠counter) (hC : counter≠3) (hSC : stride≠counter) (hS : stride≠3)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row CellWorkSize))
    (hZero : value (column 0 ws)=0)
    (hFit : value (column 3 ws)+value (column counter ws)*value (column stride ws)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+CellWorkSize*ws.length)=marker) :
    let D := multiplyAdd 0 counter stride 3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row CellWorkSize)),
      as.length≤(2*value (column counter ws)+1)*(4*(CellWorkSize*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+CellWorkSize*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit multiplyDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 2 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 3 out)=value (column 3 ws)+value (column counter ws)*value (column stride ws) ∧
      (∀ p,p≠counter→p≠3→column p out=column p ws) ∧
      u b=marker ∧ u (b+1+CellWorkSize*ws.length)=marker := by
  obtain ⟨out,hRun,hValue,hKeep⟩ := multiplyAdd_until 0 counter stride 3 hZC (by decide) hC hSC hS
    x i ws _ rfl hZero hFit
  obtain ⟨as,u,hTime,hBound,hExit,hRows,hFrame⟩ := hRun.replay b t hl hw hr
  rw [List.length_replicate] at hTime
  change (∀ p,p≤b ∨ b+CellWorkSize*ws.length<p → u p=t p) at hFrame
  exact ⟨as,u,out,hTime,hBound,hExit,hRows,hRun.live.width,hValue,hKeep,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩

theorem indexed_cell_first {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row CellWorkSize))
    (hWpos : 0<w) (hZ : value (column 0 ws)=0)
    (hA : value (column 1 ws)=a.val) (hW : value (column 2 ws)=w) (hAddr : value (column 3 ws)=1)
    (hP : value (column 4 ws)=p.val) (hStride : value (column 5 ws)=m*w)
    (hOne : value (column 7 ws)=1) (hAcc : value (column 8 ws)=0) (hFit : w<ws.length)
    (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+CellWorkSize*ws.length)=marker) :
    let W := 4*(CellWorkSize*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+CellWorkSize*ws.length
    let start := mapConfig leftPC (driveStart cellInner 0 i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row CellWorkSize)) (j : Fin (n*(m*w)+2)),
      as.length≤(2*a.val+1)*W+1+((2*p.val+1)*W+1+
        (4*(CellWorkSize*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W)) ∧
      BoundedTrace indexedCell (raw h d) cap start as ∧
      FirstExit indexedCell (raw h d) indexedCellExit start as
        (mapConfig rightPC (mapConfig rightPC
          (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver cellRegisters blockDriver) 3 j (b+1) u))))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column 8 out)=(d p a).val ∧
      (∀ r,r≠1 → r≠3 → r≠4 → r≠6 → r∉Set.range cellRegisters → column r out=column r ws) ∧
      column 0 out=column 0 ws ∧ u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  let x := raw h d
  let pos := (p.val*m+a.val)*w
  have hend : pos+w≤n*(m*w) := transition_cell_end p a
  have hp : 1+a.val*w≤pos+1 := by
    dsimp [pos]
    rw [Nat.add_mul]
    omega
  have hPos : pos+1<2^ws.length := by omega
  obtain ⟨as,t₁,u₁,hTime₁,hT₁,hE₁,hRows₁,hL₁,hValue₁,hKeep₁,hLeft₁,hRight₁⟩ :=
    cell_multiply_first 1 2 (by decide) (by decide) (by decide) (by decide)
      x i b t ws hZ (by rw [hAddr,hA,hW]; exact hp.trans_lt hPos) hl hw hr
  rw [hAddr,hA,hW] at hValue₁
  have hK₁ (j : Fin CellWorkSize) (h₁ : j≠1) (h₃ : j≠3) :
      value (column j u₁)=value (column j ws) := congrArg value (hKeep₁ j h₁ h₃)
  have hRight₁' : t₁ (b+1+CellWorkSize*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  have hCombine : 1+a.val*w+p.val*(m*w)=pos+1 := by dsimp [pos]; ring
  obtain ⟨bs,t₂,u₂,hTime₂,hT₂,hE₂,hRows₂,hL₂,hValue₂,hKeep₂,hLeft₂,hRight₂⟩ :=
    cell_multiply_first 4 5 (by decide) (by decide) (by decide) (by decide)
      x i b t₁ u₁ (by rw [hK₁ 0 (by decide) (by decide),hZ])
      (by rw [hValue₁,hK₁ 4 (by decide) (by decide),hK₁ 5 (by decide) (by decide),
              hP,hStride,hCombine,hL₁]; exact hPos) hLeft₁ hRows₁ hRight₁'
  rw [hValue₁,hK₁ 4 (by decide) (by decide),hK₁ 5 (by decide) (by decide),hP,hStride,hCombine] at hValue₂
  have hWhole : u₂.length=ws.length := hL₂.trans hL₁
  have hRight₂' : t₂ (b+1+CellWorkSize*u₂.length)=marker := by rw [hL₂]; exact hRight₂
  have hKeep (j : Fin CellWorkSize) (h₁ : j≠1) (h₃ : j≠3) (h₄ : j≠4) : column j u₂=column j ws :=
    (hKeep₂ j h₄ h₃).trans (hKeep₁ j h₁ h₃)
  have hAt (j : Fin CellWorkSize) (h₁ : j≠1) (h₃ : j≠3) (h₄ : j≠4) :
      value (column j u₂)=value (column j ws) := congrArg value (hKeep j h₁ h₃ h₄)
  obtain ⟨cs,u,out,j,hTime₃,hT₃,hE₃,hRows₃,hL₃,hResult,hSaved,hZeroLive,hLeftOut,hRightOut,hJ⟩ :=
    physical_cell_lookup_first cellRegisters 0 3 6 (by decide) (by decide) h d p a i b t₂ u₂
      ((hAt 0 (by decide) (by decide) (by decide)).trans hZ) hValue₂
      ((hAt 0 (by decide) (by decide) (by decide)).trans hZ)
      ((hAt 2 (by decide) (by decide) (by decide)).trans hW)
      ((hAt 7 (by decide) (by decide) (by decide)).trans hOne)
      ((hAt 8 (by decide) (by decide) (by decide)).trans hAcc)
      (hWhole.symm ▸ hFit) hLeft₂ hRows₂ hRight₂'
  rw [hA] at hTime₁
  rw [hK₁ 4 (by decide) (by decide),hP,hL₁] at hTime₂
  rw [hWhole] at hTime₃ hT₃ hRightOut
  rw [hL₁] at hT₂
  let up₂ := fun (_ : Fin CellProductSize) => (cellLookup cellRegisters 0 3 6).initial
  have hUp₂ : resumeConfig up₂ (driveStart cellOuter 2 i (b+1) t₂)=
      mapConfig leftPC (lookupStart (3 : Fin CellWorkSize) i (b+1) t₂) := rfl
  obtain ⟨hTail,_⟩ := hE₂.chain_bounded (drive cellOuter) (cellLookup cellRegisters 0 3 6)
    (nodeExit multiplyDone) up₂ x (0 : Fin 1) hT₂ (hUp₂.symm ▸ hT₃)
  have hTailE := linked_first_exit (drive cellOuter) (cellLookup cellRegisters 0 3 6)
    (nodeExit multiplyDone) cellLookupExit up₂ x (0 : Fin 1) hE₂ (hUp₂.symm ▸ hE₃)
  let up₁ := fun (_ : Fin CellProductSize) => cellProductTail.initial
  have hUp₁ : resumeConfig up₁ (driveStart cellInner 2 i (b+1) t₁)=
      mapConfig leftPC (driveStart cellOuter 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hE₁.chain_bounded (drive cellInner) cellProductTail (nodeExit multiplyDone)
    up₁ x (0 : Fin 1) hT₁ (hUp₁.symm ▸ hTail)
  have hAllE := linked_first_exit (drive cellInner) cellProductTail (nodeExit multiplyDone)
    (secondExit cellLookupExit) up₁ x (0 : Fin 1) hE₁ (hUp₁.symm ▸ hTailE)
  refine ⟨as++0::(bs++0::cs),u,out,j,?_,hAll,hAllE,hRows₃,hL₃.trans hWhole,hResult,
    fun r h₁ h₃ h₄ h₆ hR => (hSaved r h₆ hR).trans (hKeep r h₁ h₃ h₄),
    hZeroLive.trans (hKeep 0 (by decide) (by decide) (by decide)),hLeftOut,hRightOut,hJ⟩
  simp only [List.length_append,List.length_cons]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
