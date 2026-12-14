import P13.PhysicalTransitionCell
import P13.PhysicalLookupFirstExit
import P13.PhysicalObservedBankReturn
import P13.PhysicalInitHandoff

/-! Seek the stored first-bit address, then stream the entire dense
transition cell into a register. This uses literal read-only input
bits, not an assumed random-access table operation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev CellTailSize (C : ℕ) := 2+4*Wide.size C
abbrev CellLookupSize (C : ℕ) := (Wide.size C+(2+(2+(Wide.size C+4))))+CellTailSize C

def cellTail {C : ℕ} (sel : Fin 4↪Fin C) : Source (CellTailSize C) 1 :=
  link (fixedAdvance 1) (drive (liftDriver sel blockDriver)) advanceExit
    (fun _ => (drive (liftDriver sel blockDriver)).initial)

def cellLookup {C : ℕ} (sel : Fin 4↪Fin C) (zero addr scratch : Fin C) : Source (CellLookupSize C) 1 :=
  link (lookup zero addr scratch) (cellTail sel) lookupExit (fun _ => (cellTail sel).initial)

def cellLookupExit {C : ℕ} : Fin (CellLookupSize C)→Bool :=
  secondExit (secondExit (nodeExit blockDone))

theorem physical_numeric_cell_lookup_first {C N n m w : ℕ} (sel : Fin 4↪Fin C) (zero addr scratch : Fin C)
    (hZS : zero≠scratch) (separate : ∀ p,scratch≠sel p)
    (x : Fin N→Bool) (hSize : n*(m*w)≤N) (p : Fin n) (a : Fin m)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hAddress : value (column addr ws)=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w) (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let pos := (p.val*m+a.val)*w
    let bound := b+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let M := cellLookup sel zero addr scratch
    let start := mapConfig leftPC (lookupStart addr i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W ∧
      BoundedTrace M x bound start as ∧
      FirstExit M x cellLookupExit start as
        (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver sel blockDriver) 3 j (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=inputBlock x ((p.val*m+a.val)*w) w ∧
      (∀ r,r≠scratch → r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=pos+w+1 := by
  let pos := (p.val*m+a.val)*w
  let cap := b+1+C*ws.length
  have hP : pos+w≤N := (transition_cell_end p a).trans hSize
  let dest : Fin (N+2) := ⟨pos+1,by omega⟩
  obtain ⟨as,t₁,u₁,hS,hTrace,hExit,hRows,hLen,hKeep,hOut⟩ :=
    lookup_first zero addr scratch hZS x dest i b t ws hZ hAddress hl hw hr
  have hZ' := (hOut b (.inl le_rfl)).trans hl
  have hR' : t₁ (b+1+C*u₁.length)=marker := by rw [hLen,hOut _ (.inr (by omega)),hr]
  have hKeep' (k : Fin 4) : value (column (sel k) u₁)=value (column (sel k) ws) :=
    congrArg value (hKeep _ (Ne.symm (separate k)))
  obtain ⟨bs,u,out,j,hT,hTailS,hTailE,hRows',hLen',hValue,hSaved,hSaved0,hLeftOut,hRightOut,hJ⟩ :=
    numeric_prefix_cell_first sel x hSize p a dest b t₁ u₁ rfl
      ((hKeep' 0).trans hZero) ((hKeep' 1).trans hCount) ((hKeep' 2).trans hOne)
      ((hKeep' 3).trans hAcc) (hLen.symm ▸ hFit) hZ' hRows hR'
  rw [hLen] at hT hTailS hRightOut
  obtain ⟨hGo,hGoS⟩ := fixed_advance_replay x dest b 1 t₁ (0 : Fin 2) rfl
  let up₂ := fun (_ : Fin 2) => (drive (liftDriver sel blockDriver)).initial
  have hUp₂ : resumeConfig up₂ (advanceAt (Fin.last 1) dest (b+1) t₁)=
      driveStart (liftDriver sel blockDriver) 0 dest (b+1) t₁ := rfl
  obtain ⟨hBlock,_⟩ := hGo.chain_bounded (fixedAdvance 1) (drive (liftDriver sel blockDriver)) advanceExit up₂
    x (0 : Fin 1) (hGoS.mono (l:=cap) (by dsimp [cap]; omega)) (hUp₂.symm ▸ hTailS)
  have hBlockE := linked_first_exit (fixedAdvance 1) (drive (liftDriver sel blockDriver)) advanceExit
    (nodeExit blockDone) up₂ x (0 : Fin 1) hGo (hUp₂.symm ▸ hTailE)
  let up₁ := fun (_ : Fin (LookupSize C)) => (cellTail sel).initial
  have hUp₁ : resumeConfig up₁ (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
      (observed (C:=C) (readInput x dest) dest b t₁)))) =
        mapConfig leftPC (advanceAt 0 dest b t₁) := rfl
  obtain ⟨hAll,_⟩ := hExit.chain_bounded (lookup zero addr scratch) (cellTail sel) lookupExit up₁
    x (0 : Fin 1) hTrace (hUp₁.symm ▸ hBlock)
  have hAllE := linked_first_exit (lookup zero addr scratch) (cellTail sel) lookupExit
    (secondExit (nodeExit blockDone)) up₁ x (0 : Fin 1) hExit (hUp₁.symm ▸ hBlockE)
  refine ⟨as++0::(0::0::bs),u,out,j,?_,hAll,hAllE,hRows',hLen'.trans hLen,hValue,
    fun r hs hR => (hSaved r hR).trans (hKeep r hs),
    hSaved0.trans (hKeep _ (Ne.symm (separate 0))),hLeftOut,hRightOut,hJ⟩
  simp only [List.length_append,List.length_cons]
  change as.length+(bs.length+3)≤4*(C*ws.length)+i.val+7+(pos+2)*(4*(C*ws.length)+3)+3+
    (3*w+1)*(4*(C*ws.length)+3)
  change as.length≤4*(C*ws.length)+i.val+7+(pos+2)*(4*(C*ws.length)+3) at hS
  omega

theorem physical_prefix_cell_lookup_first {C N n m w : ℕ} (sel : Fin 4↪Fin C) (zero addr scratch : Fin C)
    (hZS : zero≠scratch) (separate : ∀ p,scratch≠sel p)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (e : DensePrefix x w d) (p : Fin n) (a : Fin m)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hAddress : value (column addr ws)=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w) (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let pos := (p.val*m+a.val)*w
    let bound := b+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let M := cellLookup sel zero addr scratch
    let start := mapConfig leftPC (lookupStart addr i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W ∧
      BoundedTrace M x bound start as ∧
      FirstExit M x cellLookupExit start as
        (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver sel blockDriver) 3 j (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=(d p a).val ∧
      (∀ r,r≠scratch → r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=pos+w+1 := by
  rw [←e.cell h p a]
  exact physical_numeric_cell_lookup_first sel zero addr scratch hZS separate x e.size p a i b t ws
    hZ hAddress hZero hCount hOne hAcc hFit hl hw hr

theorem physical_cell_lookup_first {C n m w : ℕ} (sel : Fin 4↪Fin C) (zero addr scratch : Fin C)
    (hZS : zero≠scratch) (separate : ∀ p,scratch≠sel p)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p : Fin n) (a : Fin m)
    (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hAddress : value (column addr ws)=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w) (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let pos := (p.val*m+a.val)*w
    let bound := b+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let x := raw h d
    let M := cellLookup sel zero addr scratch
    let start := mapConfig leftPC (lookupStart addr i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤4*(C*ws.length)+i.val+7+(pos+2)*W+3+(3*w+1)*W ∧
      BoundedTrace M x bound start as ∧
      FirstExit M x cellLookupExit start as
        (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver sel blockDriver) 3 j (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=(d p a).val ∧
      (∀ r,r≠scratch → r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=pos+w+1 := by
  exact physical_prefix_cell_lookup_first sel zero addr scratch hZS separate h d (raw h d) (raw_dense_prefix h d)
    p a i b t ws hZ hAddress hZero hCount hOne hAcc hFit hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
