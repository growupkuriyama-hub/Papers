import P13.PhysicalTwoHeads
import P13.PhysicalOutcomeLink

/-! A boundary failure of the first recorded head stops the pair
before the second register is touched. The second failure is
distinct in finite control, and all three exit paths are exact. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def headOK (p : Fin 5) : Bool := p=3
def headFail (p : Fin 5) : Bool := p=4

def checkedHeads (di dj : Direction) : Source HeadPairWidth 1 :=
  link (drive (firstHeadDriver di)) (drive (secondHeadDriver dj)) (nodeExit headOK)
    (fun _ => (drive (secondHeadDriver dj)).initial)

def checkedHeadsExit : Fin HeadPairWidth→Bool :=
  outcomeExit (nodeExit headFail) (nodeExit headDone)

def headOutcomeConfig {n ni nj : ℕ} (di dj : Direction) (i : Fin (n+2)) (b : ℕ)
    (u : ℕ→Symbol) (I : Fin ni) (J : Fin nj) : Config HeadPairWidth n :=
  match move di I with
  | none => mapConfig leftPC (driveStart (firstHeadDriver di) 4 i (b+1) u)
  | some _ => mapConfig rightPC (driveStart (secondHeadDriver dj) (moveTag (move dj J)) i (b+1) u)

private theorem head_split (p : Fin (5*Wide.size 6)) :
    nodeExit headDone p=(nodeExit headOK p || nodeExit headFail p) := by
  simp only [nodeExit]
  generalize ((finProdFinEquiv (m:=5) (n:=Wide.size 6)).symm p).1 = i
  exact (by decide : ∀ j : Fin 5, headDone j = (headOK j || headFail j)) i

private theorem atHead {n : ℕ} (stop : Fin 5→Bool) (D : Driver 6 5 1) (tag : Fin 5)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit (nodeExit stop) (driveStart D tag i (b+1) t)=stop tag := by
  change nodeExit stop (drivePC tag _)=stop tag
  exact exit_at_node _ _ _

theorem checked_heads_trace {n ni nj : ℕ} (di dj : Direction) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (w : List (Row 6))
    (I : Fin ni) (J : Fin nj)
    (hOne : value (column 0 w)=1) (hi : value (column 1 w)=I.val) (hNi : value (column 2 w)=ni)
    (hj : value (column 3 w)=J.val) (hNj : value (column 4 w)=nj)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+6*w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 6)),
      as.length≤6*(4*(6*w.length)+3)+1 ∧
      BoundedTrace (checkedHeads di dj) x (b+1+6*w.length) (headsStart di i b t) as ∧
      FirstExit (checkedHeads di dj) x checkedHeadsExit (headsStart di i b t) as
        (headOutcomeConfig di dj i b u I J) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      (∀ I',move di I=some I' → value (column 1 out)=I'.val) ∧
      (match move di I with
      | none => column 3 out=column 3 w
      | some _ => ∀ J',move dj J=some J' → value (column 3 out)=J'.val) ∧
      column 0 out=column 0 w ∧ column 2 out=column 2 w ∧ column 4 out=column 4 w ∧
      (∀ k,k≤b ∨ b+6*w.length<k → u k=t k) := by
  obtain ⟨mid,steps,hSteps,hFirst,hIV,hSave⟩ :=
    head_move_until di 0 1 5 2 (by decide) (by decide) x i w I hOne hi hNi
  have hLen : mid.length=w.length := hFirst.live.width
  obtain ⟨as,v,ha,hS,hX,hRows,hFrame⟩ := hFirst.replay b t hl hw hr
  change (∀ k,k≤b ∨ b+6*w.length<k → v k=t k) at hFrame
  let M := drive (firstHeadDriver di)
  let N := drive (secondHeadDriver dj)
  let resume := fun (_ : Fin (5*Wide.size 6)) => N.initial
  let z := driveStart (firstHeadDriver di) (moveTag (move di I)) i (b+1) v
  have hX' : FirstExit M x (fun p => nodeExit headOK p || nodeExit headFail p)
      (driveStart (firstHeadDriver di) 0 i (b+1) t) as z := by
    rw [←funext head_split]
    exact hX
  rw [List.length_replicate] at ha
  change as.length≤steps*(4*(6*w.length)+3) at ha
  have hKeep0 := hSave 0 (by decide) (by decide)
  have hKeep2 := hSave 2 (by decide) (by decide)
  have hKeep3 := hSave 3 (by decide) (by decide)
  have hKeep4 := hSave 4 (by decide) (by decide)
  cases hI : move di I with
  | none =>
    have hf : atExit (nodeExit headFail) z=true := by
      simp [z,atHead,hI,moveTag,headFail]
    have ⟨hExact,hTrace⟩ := outcome_left_replay M N (nodeExit headOK) (nodeExit headFail)
      (nodeExit headDone) resume x hX' hS hf
    refine ⟨as,v,mid,?_,hTrace,?_,hRows,hLen,?_,?_,hKeep0,hKeep2,hKeep4,hFrame⟩
    · have A := ha.trans (Nat.mul_le_mul_right _ hSteps)
      omega
    · simpa only [z,headOutcomeConfig,hI,moveTag,Option.isSome_none,if_false] using hExact
    · intro I' h
      simp at h
    · exact hKeep3
  | some I' =>
    have hGood : atExit (nodeExit headOK) z=true := by simp [z,atHead,hI,moveTag,headOK]
    have hBad : atExit (nodeExit headFail) z=false := by simp [z,atHead,hI,moveTag,headFail]
    have hl' := (hFrame b (.inl le_rfl)).trans hl
    have hr' : v (b+1+6*mid.length)=marker := by rw [hLen,hFrame _ (.inr (by omega)),hr]
    obtain ⟨out,cnt,hCnt,hSecond,hJV,hSave'⟩ :=
      head_move_until dj 0 3 5 4 (by decide) (by decide) x i mid J
        ((congrArg value hKeep0).trans hOne) ((congrArg value hKeep3).trans hj)
        ((congrArg value hKeep4).trans hNj)
    obtain ⟨bs,u,hb,hB,hY,hRows',hFR⟩ := hSecond.replay b v hl' hRows hr'
    rw [List.length_replicate,hLen] at hb
    change BoundedTrace N x (b+1+6*mid.length) _ _ at hB
    rw [hLen] at hB
    have hR : resumeConfig resume z=driveStart (secondHeadDriver dj) 0 i (b+1) v := rfl
    obtain ⟨hExact,hTrace⟩ := outcome_link_replay M N (nodeExit headOK) (nodeExit headFail)
      (nodeExit headDone) resume x (0 : Fin 1) hX' hS hGood hBad (hR.symm ▸ hY) (hR.symm ▸ hB)
    refine ⟨as++0::bs,u,out,?_,hTrace,?_,hRows',hSecond.live.width.trans hLen,?_,?_,
      (hSave' 0 (by decide) (by decide)).trans hKeep0,
      (hSave' 2 (by decide) (by decide)).trans hKeep2,
      (hSave' 4 (by decide) (by decide)).trans hKeep4,?_⟩
    · have A := ha.trans (Nat.mul_le_mul_right _ hSteps)
      have B := hb.trans (Nat.mul_le_mul_right _ hCnt)
      simp only [List.length_append,List.length_cons]
      omega
    · simpa only [headOutcomeConfig,hI] using hExact
    · intro I'' h
      exact (congrArg value (hSave' 1 (by decide) (by decide))).trans (hIV I'' (hI.trans h))
    · exact hJV
    · intro k hk
      exact (hFR k (by simpa only [hLen] using hk)).trans (hFrame k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
