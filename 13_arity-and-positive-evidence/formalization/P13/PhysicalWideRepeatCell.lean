import P13.PhysicalWideCell
import P13.PhysicalCopyPlan
import P13.PhysicalRepeatCell

/-! A repeatable transition-table query on a selected region of
a wider workspace. This reinitializes the destructive registers
and certifies that every caller column outside that region survives. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def mapCopyPlan {C D : ℕ} (e : Fin C↪Fin D) (plan : List (Fin C×Fin C)) : List (Fin D×Fin D) :=
  plan.map (fun p => (e p.1,e p.2))

theorem copy_origin_map {C D : ℕ} (e : Fin C↪Fin D) (plan : List (Fin C×Fin C)) (p : Fin C) :
    copyOrigin (mapCopyPlan e plan) (e p)=e (copyOrigin plan p) := by
  induction plan with
  | nil => rfl
  | cons q plan ih =>
    rcases q with ⟨a,b⟩
    change (if copyOrigin (mapCopyPlan e plan) (e p)=e b then e a else copyOrigin (mapCopyPlan e plan) (e p))=
      e (if copyOrigin plan p=b then a else copyOrigin plan p)
    simp only [ih,e.injective.eq_iff]
    split <;> rfl

def wideCellSetupPlan {C : ℕ} (e : Fin CellWorkSize↪Fin C) : List (Fin C×Fin C) :=
  mapCopyPlan e cellSetupPlan

def wideCellSetup {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Driver C 7 1 :=
  copyPlan (e 0) (wideCellSetupPlan e)

abbrev WideRepeatCellSize (C : ℕ) := 7*Wide.size C+WideIndexedCellSize C

def wideRepeatCell {C : ℕ} (e : Fin CellWorkSize↪Fin C) : Source (WideRepeatCellSize C) 1 :=
  link (drive (wideCellSetup e)) (wideIndexedCell e) (nodeExit (copyPlanExit (wideCellSetupPlan e)))
    (fun _ => (wideIndexedCell e).initial)

def wideRepeatCellExit {C : ℕ} : Fin (WideRepeatCellSize C) → Bool := secondExit wideIndexedCellExit

def wideRepeatCellStart {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) : Config (WideRepeatCellSize C) n :=
  mapConfig leftPC (driveStart (wideCellSetup e) 0 i (b+1) t)

def wideRepeatCellEnd {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) : Config (WideRepeatCellSize C) n :=
  mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (mapConfig rightPC (driveStart (liftDriver (wideCellRegisters e) blockDriver) 3 i (b+1) t)))))

theorem wide_repeat_prefix_first {C N n m w : ℕ} (e : Fin CellWorkSize↪Fin C)
    (h : n≤2^w) (d : Fin n → Fin m → Fin n) (x : Fin N→Bool) (table : DensePrefix x w d) (p : Fin n) (a : Fin m) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hStride : value (column (e 5) ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := 4*(C*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+C*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤6*W+1+
        ((2*a.val+1)*W+1+((2*p.val+1)*W+1+(4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W))) ∧
      BoundedTrace (wideRepeatCell e) x cap (wideRepeatCellStart e i b t) as ∧
      FirstExit (wideRepeatCell e) x wideRepeatCellExit (wideRepeatCellStart e i b t) as
        (wideRepeatCellEnd e j b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 8) out)=(d p a).val ∧
      (∀ r : Fin CellWorkSize,9≤r.val → column (e r) out=column (e r) ws) ∧
      (∀ r : Fin C,r∉Set.range e → column r out=column r ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  let prep := runCopies (wideCellSetupPlan e) ws
  obtain ⟨as,t₁,hTime,hPrep,hPrepE,hRows,hFrame⟩ :=
    copy_plan_first (e 0) (wideCellSetupPlan e) x i b t ws hl hw hr
  have hLen : prep.length=ws.length := runCopies_length (wideCellSetupPlan e) ws
  have hLeft := (hFrame b (.inl le_rfl)).trans hl
  have hRight : t₁ (b+1+C*prep.length)=marker := by rw [hLen,hFrame _ (.inr (by omega)),hr]
  have hCol (r s : Fin CellWorkSize) (h : copyOrigin cellSetupPlan r=s) :
      column (e r) prep=column (e s) ws := by
    rw [show prep=runCopies (mapCopyPlan e cellSetupPlan) ws from rfl,runCopies_column,copy_origin_map,h]
  have hV (r s : Fin CellWorkSize) (h : copyOrigin cellSetupPlan r=s) :
      value (column (e r) prep)=value (column (e s) ws) := congrArg value (hCol r s h)
  obtain ⟨bs,u,out,j,hB,hS,hE,hR,hL,hResult,hKeep,hZero,hLeftOut,hRightOut,hJ⟩ :=
    wide_indexed_prefix_first e h d x table p a i b t₁ prep hWpos
      ((hV 0 0 (by decide)).trans hZ) ((hV 1 9 (by decide)).trans hA)
      ((hV 2 11 (by decide)).trans hW) ((hV 3 12 (by decide)).trans hOne)
      ((hV 4 10 (by decide)).trans hP) ((hV 5 5 (by decide)).trans hStride)
      ((hV 7 12 (by decide)).trans hOne) ((hV 8 0 (by decide)).trans hZ)
      (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hLeft hRows hRight
  rw [hLen] at hB hS hRightOut
  let up := fun (_ : Fin (7*Wide.size C)) => (wideIndexedCell e).initial
  have hUp : resumeConfig up (driveStart (wideCellSetup e) 6 i (b+1) t₁)=
      mapConfig leftPC (driveStart (wideCellInner e) 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hPrepE.chain_bounded (drive (wideCellSetup e)) (wideIndexedCell e)
    (nodeExit (copyPlanExit (wideCellSetupPlan e))) up x (0 : Fin 1) hPrep (hUp.symm ▸ hS)
  have hAllE := linked_first_exit (drive (wideCellSetup e)) (wideIndexedCell e)
    (nodeExit (copyPlanExit (wideCellSetupPlan e))) wideIndexedCellExit up x (0 : Fin 1) hPrepE
    (hUp.symm ▸ hE)
  have nh (r : Fin CellWorkSize) (hR : ∀ k,cellRegisters k≠r) :
      e r∉Set.range (wideCellRegisters e) := fun ⟨k,hk⟩ => hR k (e.injective hk)
  have hInside (r : Fin CellWorkSize) (hr : 9≤r.val) : column (e r) out=column (e r) ws := by
    have he : ∀ r : Fin CellWorkSize,9≤r.val → r≠1 ∧ r≠3 ∧ r≠4 ∧ r≠6 ∧
        (∀ k,cellRegisters k≠r) ∧ copyOrigin cellSetupPlan r=r := by decide
    obtain ⟨r₁,r₃,r₄,r₆,hR,ho⟩ := he r hr
    exact (hKeep _ (fun p => r₁ (e.injective p)) (fun p => r₃ (e.injective p))
      (fun p => r₄ (e.injective p)) (fun p => r₆ (e.injective p)) (nh r hR)).trans (hCol r r ho)
  have hOutside (r : Fin C) (hr : r∉Set.range e) : column r out=column r ws := by
    have hn : ∀ k,r≠e k := fun k hk => hr ⟨k,hk.symm⟩
    have h₁ := hKeep r (hn 1) (hn 3) (hn 4) (hn 6) (fun ⟨k,hk⟩ => hr ⟨cellRegisters k,hk⟩)
    have h₂ : column r prep=column r ws := by
      apply runCopies_protect
      intro p hp
      change p∈cellSetupPlan.map (fun q => (e q.1,e q.2)) at hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact hn q.2
    exact h₁.trans h₂
  have hStrideOut : column (e 5) out=column (e 5) ws := by
    have hn₅ (k : Fin CellWorkSize) (hk : (5 : Fin CellWorkSize)≠k) : e 5≠e k :=
      fun h => hk (e.injective h)
    exact (hKeep _ (hn₅ 1 (by decide)) (hn₅ 3 (by decide)) (hn₅ 4 (by decide)) (hn₅ 6 (by decide))
      (nh 5 (by decide))).trans (hCol 5 5 (by decide))
  refine ⟨as++0::bs,u,out,j,?_,hAll,hAllE,hR,hL.trans hLen,hResult,hInside,hOutside,
    hZero.trans (hCol 0 0 (by decide)),hStrideOut,hLeftOut,hRightOut,hJ⟩
  simp only [List.length_append,List.length_cons]
  change as.length≤6*(4*(C*ws.length)+3) at hTime
  omega

theorem wide_repeat_cell_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C)
    (h : n≤2^w) (d : Fin n → Fin m → Fin n) (p : Fin n) (a : Fin m) (i : Fin (n*(m*w)+2)) (b : ℕ)
    (t : ℕ → Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hStride : value (column (e 5) ws)=m*w)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let W := 4*(C*ws.length)+3
    let pos := (p.val*m+a.val)*w
    let cap := b+1+C*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤6*W+1+
        ((2*a.val+1)*W+1+((2*p.val+1)*W+1+(4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W))) ∧
      BoundedTrace (wideRepeatCell e) (raw h d) cap (wideRepeatCellStart e i b t) as ∧
      FirstExit (wideRepeatCell e) (raw h d) wideRepeatCellExit (wideRepeatCellStart e i b t) as
        (wideRepeatCellEnd e j b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (e 8) out)=(d p a).val ∧
      (∀ r : Fin CellWorkSize,9≤r.val → column (e r) out=column (e r) ws) ∧
      (∀ r : Fin C,r∉Set.range e → column r out=column r ws) ∧
      column (e 0) out=column (e 0) ws ∧ column (e 5) out=column (e 5) ws ∧
      u b=marker ∧ u cap=marker ∧ j.val=pos+w+1 := by
  exact wide_repeat_prefix_first e h d (raw h d) (raw_dense_prefix h d) p a i b t ws hWpos hZ hA hP hW hOne hStride hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
