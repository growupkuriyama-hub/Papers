import P13.PhysicalHeadMove
import P13.PhysicalFirstExitLink

/-! Physically move both recorded heads on one bank, sharing the
scratch register. The first move's address remains live while
the second move is checked. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev HeadPairWidth := (5*Wide.size 6)+(5*Wide.size 6)

def firstHeadDriver (d : Direction) : Driver 6 5 1 := headDriver d 0 1 5 2
def secondHeadDriver (d : Direction) : Driver 6 5 1 := headDriver d 0 3 5 4

def bothHeads (di dj : Direction) : Source HeadPairWidth 1 :=
  link (drive (firstHeadDriver di)) (drive (secondHeadDriver dj)) (nodeExit headDone)
    (fun _ => (drive (secondHeadDriver dj)).initial)

def headsStart {n : ℕ} (di : Direction) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config HeadPairWidth n :=
  mapConfig leftPC (driveStart (firstHeadDriver di) 0 i (b+1) t)

def headsEnd {n : ℕ} (dj : Direction) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config HeadPairWidth n :=
  mapConfig rightPC (driveStart (secondHeadDriver dj) 3 i (b+1) t)

theorem both_heads_valid_trace {n ni nj : ℕ} (di dj : Direction) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (w : List (Row 6))
    (I I' : Fin ni) (J J' : Fin nj) (hI : move di I=some I') (hJ : move dj J=some J')
    (hOne : value (column 0 w)=1) (hi : value (column 1 w)=I.val) (hNi : value (column 2 w)=ni)
    (hj : value (column 3 w)=J.val) (hNj : value (column 4 w)=nj)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+6*w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 6)),
      as.length≤6*(4*(6*w.length)+3)+1 ∧
      BoundedTrace (bothHeads di dj) x (b+1+6*w.length) (headsStart di i b t) as ∧
      FirstExit (bothHeads di dj) x (secondExit (nodeExit headDone)) (headsStart di i b t) as
        (headsEnd dj i b u) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      value (column 1 out)=I'.val ∧ value (column 3 out)=J'.val ∧
      column 0 out=column 0 w ∧ column 2 out=column 2 w ∧ column 4 out=column 4 w ∧
      (∀ k,k≤b ∨ b+6*w.length<k → u k=t k) := by
  obtain ⟨mid,steps,hSteps,hFirst,hIV,hSave⟩ :=
    head_move_until di 0 1 5 2 (by decide) (by decide) x i w I hOne hi hNi
  rw [hI] at hFirst
  have hI' : value (column 1 mid)=I'.val := hIV I' hI
  have hLen : mid.length=w.length := hFirst.live.width
  obtain ⟨as,v,ha,hS,hX,hRows,hFrame⟩ := hFirst.replay b t hl hw hr
  change (∀ k,k≤b ∨ b+6*w.length<k → v k=t k) at hFrame
  have hl' := (hFrame b (.inl le_rfl)).trans hl
  have hr' : v (b+1+6*mid.length)=marker := by rw [hLen,hFrame _ (.inr (by omega)),hr]
  have hOne' := (congrArg value (hSave 0 (by decide) (by decide))).trans hOne
  have hj' := (congrArg value (hSave 3 (by decide) (by decide))).trans hj
  have hNj' := (congrArg value (hSave 4 (by decide) (by decide))).trans hNj
  obtain ⟨out,cnt,hCnt,hSecond,hJV,hSave'⟩ :=
    head_move_until dj 0 3 5 4 (by decide) (by decide) x i mid J hOne' hj' hNj'
  rw [hJ] at hSecond
  have hLen' : out.length=w.length := hSecond.live.width.trans hLen
  obtain ⟨bs,u,hb,hB,hY,hRows',hFR⟩ := hSecond.replay b v hl' hRows hr'
  rw [List.length_replicate,hLen] at hb
  rw [List.length_replicate] at ha
  change as.length≤steps*(4*(6*w.length)+3) at ha
  change BoundedTrace _ _ (b+1+6*mid.length) _ _ at hB
  rw [hLen] at hB
  let resume := fun (_ : Fin (5*Wide.size 6)) => (drive (secondHeadDriver dj)).initial
  have hR : resumeConfig resume (driveStart (firstHeadDriver di) 3 i (b+1) v)=
      driveStart (secondHeadDriver dj) 0 i (b+1) v := rfl
  have hX' : FirstExit (drive (firstHeadDriver di)) x (nodeExit headDone)
      (driveStart (firstHeadDriver di) 0 i (b+1) t) as (driveStart (firstHeadDriver di) 3 i (b+1) v) := hX
  have hY' : FirstExit (drive (secondHeadDriver dj)) x (nodeExit headDone)
      (driveStart (secondHeadDriver dj) 0 i (b+1) v) bs
      (driveStart (secondHeadDriver dj) 3 i (b+1) u) := hY
  obtain ⟨hTrace,_⟩ := hX'.chain_bounded (drive (firstHeadDriver di)) (drive (secondHeadDriver dj))
    (nodeExit headDone) resume x (0 : Fin 1) hS (hR.symm ▸ hB)
  have hExact := linked_first_exit (drive (firstHeadDriver di)) (drive (secondHeadDriver dj))
    (nodeExit headDone) (nodeExit headDone) resume x (0 : Fin 1) hX' (hR.symm ▸ hY')
  refine ⟨as++0::bs,u,out,?_,hTrace,hExact,hRows',hLen',
    (congrArg value (hSave' 1 (by decide) (by decide))).trans hI',hJV J' hJ,
    (hSave' 0 (by decide) (by decide)).trans (hSave 0 (by decide) (by decide)),
    (hSave' 2 (by decide) (by decide)).trans (hSave 2 (by decide) (by decide)),
    (hSave' 4 (by decide) (by decide)).trans (hSave 4 (by decide) (by decide)),?_⟩
  · have A := ha.trans (Nat.mul_le_mul_right _ hSteps)
    have B := hb.trans (Nat.mul_le_mul_right _ hCnt)
    simp only [List.length_append,List.length_cons]
    omega
  · intro k hk
    exact (hFR k (by simpa only [hLen] using hk)).trans (hFrame k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
