import P13.PhysicalComputedCell
import P13.PhysicalCopyPlan

/-! A repeatable table cell call initializes its destructive scratch
columns from protected parameters. It may be invoked again with a
different stored state or letter without recreating the physical
bank or touching unrelated caller columns. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def cellSetupPlan : List (Fin CellWorkSize×Fin CellWorkSize) :=
  [(9,1),(11,2),(12,3),(10,4),(12,7),(0,8)]

def cellSetup : Driver CellWorkSize 7 1 := copyPlan 0 cellSetupPlan

abbrev RepeatCellSize := 7*Wide.size CellWorkSize+IndexedCellSize

def repeatCell : Source RepeatCellSize 1 :=
  link (drive cellSetup) indexedCell (nodeExit (copyPlanExit cellSetupPlan)) (fun _ => indexedCell.initial)

def repeatCellExit : Fin RepeatCellSize→Bool := secondExit indexedCellExit

def repeatCellStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config RepeatCellSize n :=
  mapConfig leftPC (driveStart cellSetup 0 i (b+1) t)

def repeatCellEnd {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config RepeatCellSize n :=
  mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (mapConfig rightPC (driveStart (liftDriver cellRegisters blockDriver) 3 i (b+1) t)))))

theorem repeat_cell_first {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row CellWorkSize))
    (hWpos : 0<w) (hZ : value (column 0 ws)=0)
    (hA : value (column 9 ws)=a.val) (hP : value (column 10 ws)=p.val)
    (hW : value (column 11 ws)=w) (hOne : value (column 12 ws)=1)
    (hStride : value (column 5 ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+CellWorkSize*ws.length)=marker) :
    let W := 4*(CellWorkSize*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+CellWorkSize*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row CellWorkSize)) (j : Fin (n*(m*w)+2)),
      as.length≤6*W+1+
        ((2*a.val+1)*W+1+((2*p.val+1)*W+1+
          (4*(CellWorkSize*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W))) ∧
      BoundedTrace repeatCell (raw h d) cap (repeatCellStart i b t) as ∧
      FirstExit repeatCell (raw h d) repeatCellExit (repeatCellStart i b t) as (repeatCellEnd j b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column 8 out)=(d p a).val ∧
      (∀ r,9≤r.val→column r out=column r ws) ∧
      column 0 out=column 0 ws ∧ column 5 out=column 5 ws ∧ u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  let x := raw h d
  let prep := runCopies cellSetupPlan ws
  obtain ⟨as,t₁,hTime,hPrep,hPrepE,hRows,hFrame⟩ := copy_plan_first 0 cellSetupPlan x i b t ws hl hw hr
  have hLen : prep.length=ws.length := runCopies_length cellSetupPlan ws
  have hLeft : t₁ b=marker := (hFrame b (.inl le_rfl)).trans hl
  have hRight : t₁ (b+1+CellWorkSize*prep.length)=marker := by
    rw [hLen,hFrame _ (.inr (by omega)),hr]
  have hCol (r s : Fin CellWorkSize) (h : copyOrigin cellSetupPlan r=s) :
      value (column r prep)=value (column s ws) := congrArg value ((runCopies_column cellSetupPlan ws r).trans
        (congrArg (fun j => column j ws) h))
  obtain ⟨bs,u,out,j,hB,hS,hE,hR,hL,hV,hKeep,hKeep0,hLeftOut,hRightOut,hJ⟩ := indexed_cell_first h d p a i b t₁ prep hWpos
    ((hCol 0 0 (by decide)).trans hZ) ((hCol 1 9 (by decide)).trans hA) ((hCol 2 11 (by decide)).trans hW)
    ((hCol 3 12 (by decide)).trans hOne) ((hCol 4 10 (by decide)).trans hP)
    ((hCol 5 5 (by decide)).trans hStride) ((hCol 7 12 (by decide)).trans hOne)
    ((hCol 8 0 (by decide)).trans hZ) (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hLeft hRows hRight
  rw [hLen] at hB hS hRightOut
  let up := fun (_ : Fin (7*Wide.size CellWorkSize)) => indexedCell.initial
  have hRet : resumeConfig up (driveStart cellSetup 6 i (b+1) t₁)=
      mapConfig leftPC (driveStart cellInner 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hPrepE.chain_bounded (drive cellSetup) indexedCell (nodeExit (copyPlanExit cellSetupPlan))
    up x (0 : Fin 1) hPrep (hRet.symm ▸ hS)
  have hAllE := linked_first_exit (drive cellSetup) indexedCell (nodeExit (copyPlanExit cellSetupPlan))
    indexedCellExit up x (0 : Fin 1) hPrepE (hRet.symm ▸ hE)
  have hSaved (r : Fin CellWorkSize) (h₁ : r≠1) (h₃ : r≠3) (h₄ : r≠4) (h₆ : r≠6)
      (h₂ : r∉Set.range cellRegisters) (hs : copyOrigin cellSetupPlan r=r) : column r out=column r ws :=
    (hKeep r h₁ h₃ h₄ h₆ h₂).trans ((runCopies_column cellSetupPlan ws r).trans (congrArg (fun j => column j ws) hs))
  have hPreserve (r : Fin CellWorkSize) (h : 9≤r.val) : column r out=column r ws := by
    have hg : ∀ k : Fin CellWorkSize, 9≤k.val → k≠1 ∧ k≠3 ∧ k≠4 ∧ k≠6 ∧
        (∀ p,cellRegisters p≠k) ∧ copyOrigin cellSetupPlan k=k := by decide
    obtain ⟨h₁,h₃,h₄,h₆,h₂,hs⟩ := hg r h
    exact hSaved r h₁ h₃ h₄ h₆ (fun ⟨p,he⟩ => h₂ p he) hs
  have hZero : column 0 out=column 0 ws :=
    hKeep0.trans ((runCopies_column cellSetupPlan ws 0).trans (by rfl))
  refine ⟨as++0::bs,u,out,j,?_,hAll,hAllE,hR,hL.trans hLen,hV,hPreserve,hZero,?_,hLeftOut,hRightOut,hJ⟩
  · simp only [List.length_append,List.length_cons]
    change as.length≤6*(4*(CellWorkSize*ws.length)+3) at hTime
    omega
  · exact hSaved 5 (by decide) (by decide) (by decide) (by decide)
      (fun ⟨p,he⟩ => (by decide : ∀ p,cellRegisters p≠5) p he) (by decide)

end P13.Diagnostics.Indexed.PhysicalAdapter
