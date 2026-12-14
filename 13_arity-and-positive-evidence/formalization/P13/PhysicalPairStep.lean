import P13.PhysicalRepeatCell

/-! A physical pair-graph step: read the two cells for one letter,
preserve the first result, and return the exact image pair. The
second call reuses the same bank and read-only input tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def pairStorePlan : List (Fin CellWorkSize×Fin CellWorkSize) := [(8,14),(13,10)]
def pairStore : Driver CellWorkSize 3 1 := copyPlan 0 pairStorePlan

abbrev PairCellSize := RepeatCellSize+(3*Wide.size CellWorkSize+RepeatCellSize)

def pairCellTail : Source (3*Wide.size CellWorkSize+RepeatCellSize) 1 :=
  link (drive pairStore) repeatCell (nodeExit (copyPlanExit pairStorePlan)) (fun _ => repeatCell.initial)

def pairCell : Source PairCellSize 1 :=
  link repeatCell pairCellTail repeatCellExit (fun _ => pairCellTail.initial)

def pairCellExit : Fin PairCellSize→Bool := secondExit (secondExit repeatCellExit)

def cellDebit (rows w pos a p i : ℕ) : ℕ :=
  let W := 4*(CellWorkSize*rows)+3
  6*W+1+((2*a+1)*W+1+((2*p+1)*W+1+(4*(CellWorkSize*rows)+i+7+(pos+2)*W+3+(3*w+1)*W)))

theorem physical_pair_step_first {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p q : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row CellWorkSize))
    (hWpos : 0<w) (hZ : value (column 0 ws)=0)
    (hA : value (column 9 ws)=a.val) (hP : value (column 10 ws)=p.val)
    (hW : value (column 11 ws)=w) (hOne : value (column 12 ws)=1)
    (hQ : value (column 13 ws)=q.val) (hStride : value (column 5 ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+CellWorkSize*ws.length)=marker) :
    let posP := (p.val*m+a.val)*w
    let posQ := (q.val*m+a.val)*w
    let cap := b+1+CellWorkSize*ws.length
    let start := mapConfig leftPC (repeatCellStart i b t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row CellWorkSize)) (j : Fin (n*(m*w)+2)),
      as.length≤cellDebit ws.length w posP a.val p.val i.val+1+
        (2*(4*(CellWorkSize*ws.length)+3)+1+
          cellDebit ws.length w posQ a.val q.val (posP+w+1)) ∧
      BoundedTrace pairCell (raw h d) cap start as ∧
      FirstExit pairCell (raw h d) pairCellExit start as
        (mapConfig rightPC (mapConfig rightPC (repeatCellEnd j b u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 14 out)=(d p a).val ∧ value (column 8 out)=(d q a).val ∧
      column 15 out=column 15 ws ∧ j.val=posQ+w+1 := by
  let x := raw h d
  obtain ⟨as,t₁,u₁,j₁,hA₁,hS₁,hE₁,hRows₁,hL₁,hV₁,hKeep₁,hZero₁,hStride₁,hLeft₁,hRight₁,hJ₁⟩ :=
    repeat_cell_first h d p a i b t ws hWpos hZ hA hP hW hOne hStride hFit hCap hl hw hr
  have hRight₁' : t₁ (b+1+CellWorkSize*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  let middle := runCopies pairStorePlan u₁
  obtain ⟨bs,t₂,hA₂,hS₂,hE₂,hRows₂,hOut₂⟩ :=
    copy_plan_first 0 pairStorePlan x j₁ b t₁ u₁ hLeft₁ hRows₁ hRight₁'
  have hL₂ : middle.length=u₁.length := runCopies_length pairStorePlan u₁
  have hLen : middle.length=ws.length := hL₂.trans hL₁
  have hLeft₂ := (hOut₂ b (.inl le_rfl)).trans hLeft₁
  have hRight₂ : t₂ (b+1+CellWorkSize*middle.length)=marker := by
    rw [hL₂,hOut₂ _ (.inr (by omega))]
    exact hRight₁'
  have hCopy (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) :
      column r middle=column s u₁ :=
    (runCopies_column pairStorePlan u₁ r).trans (congrArg (fun j => column j u₁) h)
  have hMid (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) :
      value (column r middle)=value (column s u₁) := congrArg value (hCopy r s h)
  have hValue₂ (r s : Fin CellWorkSize) (h : copyOrigin pairStorePlan r=s) (hs : 9≤s.val) :
      value (column r middle)=value (column s ws) :=
    (hMid r s h).trans (congrArg value (hKeep₁ s hs))
  obtain ⟨cs,u,out,j,hA₃,hS₃,hE₃,hRows₃,hL₃,hV₃,hKeep₃,_,_,_,_,hJ⟩ :=
    repeat_cell_first h d q a j₁ b t₂ middle hWpos
      ((hMid 0 0 (by decide)).trans ((congrArg value hZero₁).trans hZ))
      ((hValue₂ 9 9 (by decide) (by decide)).trans hA)
      ((hValue₂ 10 13 (by decide) (by decide)).trans hQ)
      ((hValue₂ 11 11 (by decide) (by decide)).trans hW)
      ((hValue₂ 12 12 (by decide) (by decide)).trans hOne)
      ((hMid 5 5 (by decide)).trans ((congrArg value hStride₁).trans hStride))
      (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hLeft₂ hRows₂ hRight₂
  rw [hL₁] at hA₂ hS₂
  rw [hLen,hJ₁] at hA₃
  rw [hLen] at hS₃
  let up₂ := fun (_ : Fin (3*Wide.size CellWorkSize)) => repeatCell.initial
  have hUp₂ : resumeConfig up₂ (driveStart pairStore 2 j₁ (b+1) t₂)=repeatCellStart j₁ b t₂ := rfl
  obtain ⟨hTail,_⟩ := hE₂.chain_bounded (drive pairStore) repeatCell (nodeExit (copyPlanExit pairStorePlan))
    up₂ x (0 : Fin 1) hS₂ (hUp₂.symm ▸ hS₃)
  have hTailE := linked_first_exit (drive pairStore) repeatCell (nodeExit (copyPlanExit pairStorePlan))
    repeatCellExit up₂ x (0 : Fin 1) hE₂ (hUp₂.symm ▸ hE₃)
  let up₁ := fun (_ : Fin RepeatCellSize) => pairCellTail.initial
  have hUp₁ : resumeConfig up₁ (repeatCellEnd j₁ b t₁)=
      mapConfig leftPC (driveStart pairStore 0 j₁ (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hE₁.chain_bounded repeatCell pairCellTail repeatCellExit up₁
    x (0 : Fin 1) hS₁ (hUp₁.symm ▸ hTail)
  have hAllE := linked_first_exit repeatCell pairCellTail repeatCellExit (secondExit repeatCellExit)
    up₁ x (0 : Fin 1) hE₁ (hUp₁.symm ▸ hTailE)
  have hFirstValue : value (column 14 out)=(d p a).val :=
    ((congrArg value (hKeep₃ 14 (by decide))).trans (hMid 14 8 (by decide))).trans hV₁
  have hProtect := (hKeep₃ 15 (by decide)).trans ((hCopy 15 15 (by decide)).trans (hKeep₁ 15 (by decide)))
  refine ⟨as++0::(bs++0::cs),u,out,j,?_,hAll,hAllE,hRows₃,hL₃.trans hLen,hFirstValue,hV₃,hProtect,hJ⟩
  simp only [List.length_append,List.length_cons,cellDebit]
  change bs.length≤2*(4*(CellWorkSize*ws.length)+3) at hA₂
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
