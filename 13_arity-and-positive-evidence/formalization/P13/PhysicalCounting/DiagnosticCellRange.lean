import P13.PhysicalCellLookup
import P13.PhysicalCounting.TwoTrackVertexRange

/-! Read a numeric cell without assuming that it encodes a state,
then compare it with the stored number of states. A cell equal to
the number of states is rejected. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def cellRangeCheck {C : ℕ} (sel : Fin 4↪Fin C) (zero addr seek states scratch : Fin C) :=
  let D := vertexDriver states (sel 3) scratch
  link (cellLookup sel zero addr seek) (drive D) cellLookupExit (fun _ => (drive D).initial)

def cellRangeExit {C : ℕ} : Fin (CellLookupSize C+4*Wide.size C)→Bool :=
  secondExit (nodeExit vertexStop)

theorem physical_cell_range_first {C N n m w : ℕ} (sel : Fin 4↪Fin C)
    (zero addr seek states scratch : Fin C)
    (hSeek : zero≠seek) (hDisj : ∀ k,seek≠sel k)
    (hStatesSeek : states≠seek) (hStatesSel : states∉Set.range sel) (hScratch : states≠scratch)
    (x : Fin N→Bool) (hSize : n*(m*w)≤N) (p : Fin n) (a : Fin m)
    (i : Fin (N+2)) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hAddress : value (column addr ws)=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0) (hCount : value (column (sel 1) ws)=w)
    (hOne : value (column (sel 2) ws)=1) (hAcc : value (column (sel 3) ws)=0)
    (hStateCount : value (column states ws)=n) (hFit : w<ws.length)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let M := cellRangeCheck sel zero addr seek states scratch
    let D := vertexDriver states (sel 3) scratch
    let pos := (p.val*m+a.val)*w
    let ok := decide (inputBlock x pos w<n)
    let cap := origin+1+C*ws.length
    let W := 4*(C*ws.length)+3
    let start := mapConfig (leftPC (r:=4*Wide.size C))
      (mapConfig (leftPC (r:=CellTailSize C)) (lookupStart addr i (origin+1) t))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row C)) (j : Fin (N+2)),
      as.length≤4*(C*ws.length)+i.val+7+(pos+2)*W+4+(3*w+3)*W ∧
      j.val=pos+w+1 ∧ BoundedTrace M x cap start as ∧
      FirstExit M x cellRangeExit start as (mapConfig rightPC (driveStart D (vertexResult ok) j (origin+1) u)) ∧
      Rows u (origin+1) zs ∧ zs.length=ws.length ∧ u origin=marker ∧ u cap=marker ∧
      (∀ k, k≠seek → k≠scratch → k∉Set.range sel → column k zs=column k ws) := by
  let D := vertexDriver states (sel 3) scratch
  let resume := fun (_ : Fin (CellLookupSize C)) => (drive D).initial
  obtain ⟨as,v,out,j,hTime,hBound,hExit,hData,hLen,hCell,hKeep,hSave,hLeft,hRight,hJ⟩ :=
    physical_numeric_cell_lookup_first sel zero addr seek hSeek hDisj x hSize p a i origin t ws
      hZ hAddress hZero hCount hOne hAcc hFit hl hRows hr
  have hN := (congrArg value (hKeep states hStatesSeek hStatesSel)).trans hStateCount
  obtain ⟨bs,u,hRangeTime,hRangeBound,hRangeExit,hRowsOut,hFrame⟩ :=
    vertex_range_first_exit states (sel 3) scratch hScratch x j origin v out hLeft hData (by rwa [hLen])
  rw [hN,hCell] at hRangeExit
  rw [hLen] at hRangeTime hRangeBound hFrame
  have hResume : resumeConfig resume
      (mapConfig rightPC (mapConfig rightPC (driveStart (liftDriver sel blockDriver) 3 j (origin+1) v))) =
      driveStart D 0 j (origin+1) v := rfl
  obtain ⟨hAll,_⟩ := hExit.chain_bounded (cellLookup sel zero addr seek) (drive D) cellLookupExit
    resume x (0 : Fin 1) hBound (hResume.symm ▸ hRangeBound)
  have hAllExit := linked_first_exit (cellLookup sel zero addr seek) (drive D) cellLookupExit
    (nodeExit vertexStop) resume x (0 : Fin 1) hExit (hResume.symm ▸ hRangeExit)
  refine ⟨as++0::bs,u,vertexRows states (sel 3) scratch out,j,?_,hJ,hAll,hAllExit,hRowsOut,
    (vertexRows_length ..).trans hLen,(hFrame _ (.inl le_rfl)).trans hLeft,
    (hFrame _ (.inr (by omega))).trans hRight,
    fun k hk hs hOutside => (vertexRows_other states (sel 3) scratch k hs out).trans (hKeep k hk hOutside)⟩
  simp only [List.length_append,List.length_cons]
  rw [show 3*w+3=(3*w+1)+2 by omega]
  simp only [Nat.add_mul,Nat.one_mul] at hTime hRangeTime ⊢
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
