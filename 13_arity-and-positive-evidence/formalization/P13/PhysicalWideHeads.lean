import P13.PhysicalCheckedHeads

/-! Place both recorded head registers in any disjoint six columns
of a wider bank. The additional columns serve addressed input or
caller registers and are preserved by all head outcomes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev WideHeadWidth (C : ℕ) := (5*Wide.size C)+(5*Wide.size C)

def wideFirstDriver {C : ℕ} (sel : Fin 6↪Fin C) (d : Direction) : Driver C 5 1 :=
  headDriver d (sel 0) (sel 1) (sel 5) (sel 2)

def wideSecondDriver {C : ℕ} (sel : Fin 6↪Fin C) (d : Direction) : Driver C 5 1 :=
  headDriver d (sel 0) (sel 3) (sel 5) (sel 4)

def wideCheckedHeads {C : ℕ} (sel : Fin 6↪Fin C) (di dj : Direction) : Source (WideHeadWidth C) 1 :=
  link (drive (wideFirstDriver sel di)) (drive (wideSecondDriver sel dj)) (nodeExit headOK)
    (fun _ => (drive (wideSecondDriver sel dj)).initial)

def wideHeadsStart {C n : ℕ} (sel : Fin 6↪Fin C) (di : Direction)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (WideHeadWidth C) n :=
  mapConfig leftPC (driveStart (wideFirstDriver sel di) 0 i (b+1) t)

def wideHeadsExit {C : ℕ} : Fin (WideHeadWidth C)→Bool :=
  outcomeExit (nodeExit headFail) (nodeExit headDone)

def wideHeadOutcome {C n ni nj : ℕ} (sel : Fin 6↪Fin C) (di dj : Direction) (i : Fin (n+2)) (b : ℕ)
    (u : ℕ→Symbol) (I : Fin ni) (J : Fin nj) : Config (WideHeadWidth C) n :=
  match move di I with
  | none => mapConfig leftPC (driveStart (wideFirstDriver sel di) 4 i (b+1) u)
  | some _ => mapConfig rightPC (driveStart (wideSecondDriver sel dj) (moveTag (move dj J)) i (b+1) u)

private theorem aside {C : ℕ} (sel : Fin 6↪Fin C) (a b : Fin 6) (h : a≠b) : sel a≠sel b :=
  fun eq => h (sel.injective eq)

private theorem wide_head_split {C : ℕ} (p : Fin (5*Wide.size C)) :
    nodeExit headDone p=(nodeExit headOK p || nodeExit headFail p) := by
  simp only [nodeExit]
  generalize ((finProdFinEquiv (m:=5) (n:=Wide.size C)).symm p).1 = i
  exact (by decide : ∀ j : Fin 5, headDone j = (headOK j || headFail j)) i

private theorem atWideHead {C n : ℕ} (stop : Fin 5→Bool) (D : Driver C 5 1) (tag : Fin 5)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit (nodeExit stop) (driveStart D tag i (b+1) t)=stop tag := by
  change nodeExit stop (drivePC tag _)=stop tag
  exact exit_at_node _ _ _

theorem wide_checked_heads_trace {C n ni nj : ℕ} (sel : Fin 6↪Fin C) (di dj : Direction) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (w : List (Row C))
    (I : Fin ni) (J : Fin nj)
    (hOne : value (column (sel 0) w)=1) (hi : value (column (sel 1) w)=I.val) (hNi : value (column (sel 2) w)=ni)
    (hj : value (column (sel 3) w)=J.val) (hNj : value (column (sel 4) w)=nj)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+C*w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤6*(4*(C*w.length)+3)+1 ∧
      BoundedTrace (wideCheckedHeads sel di dj) x (b+1+C*w.length) (wideHeadsStart sel di i b t) as ∧
      FirstExit (wideCheckedHeads sel di dj) x wideHeadsExit (wideHeadsStart sel di i b t) as
        (wideHeadOutcome sel di dj i b u I J) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      (∀ I',move di I=some I' → value (column (sel 1) out)=I'.val) ∧
      (match move di I with
      | none => column (sel 3) out=column (sel 3) w
      | some _ => ∀ J',move dj J=some J' → value (column (sel 3) out)=J'.val) ∧
      (∀ p,p≠sel 1 → p≠sel 3 → p≠sel 5 → column p out=column p w) ∧
      (∀ k,k≤b ∨ b+C*w.length<k → u k=t k) := by
  obtain ⟨mid,steps,hSteps,hFirst,hIV,hSave⟩ :=
    head_move_until di (sel 0) (sel 1) (sel 5) (sel 2)
      (aside sel 2 5 (by decide)) (aside sel 1 5 (by decide)) x i w I hOne hi hNi
  have hLen : mid.length=w.length := hFirst.live.width
  obtain ⟨as,v,ha,hS,hX,hRows,hFrame⟩ := hFirst.replay b t hl hw hr
  change (∀ k,k≤b ∨ b+C*w.length<k → v k=t k) at hFrame
  let M := drive (wideFirstDriver sel di)
  let N := drive (wideSecondDriver sel dj)
  let resume := fun (_ : Fin (5*Wide.size C)) => N.initial
  let z := driveStart (wideFirstDriver sel di) (moveTag (move di I)) i (b+1) v
  have hX' : FirstExit M x (fun p => nodeExit headOK p || nodeExit headFail p)
      (driveStart (wideFirstDriver sel di) 0 i (b+1) t) as z := by
    rw [←funext wide_head_split]
    exact hX
  rw [List.length_replicate] at ha
  change as.length≤steps*(4*(C*w.length)+3) at ha
  have hKeep0 := hSave (sel 0) (aside sel 0 1 (by decide)) (aside sel 0 5 (by decide))
  have hKeep3 := hSave (sel 3) (aside sel 3 1 (by decide)) (aside sel 3 5 (by decide))
  have hKeep4 := hSave (sel 4) (aside sel 4 1 (by decide)) (aside sel 4 5 (by decide))
  cases hI : move di I with
  | none =>
    have hf : atExit (nodeExit headFail) z=true := by
      simp [z,atWideHead,hI,moveTag,headFail]
    have ⟨hExact,hTrace⟩ := outcome_left_replay M N (nodeExit headOK) (nodeExit headFail)
      (nodeExit headDone) resume x hX' hS hf
    refine ⟨as,v,mid,?_,hTrace,?_,hRows,hLen,?_,?_,(fun p ha _ hs => hSave p ha hs),hFrame⟩
    · have A := ha.trans (Nat.mul_le_mul_right _ hSteps)
      omega
    · simpa only [z,wideHeadOutcome,hI,moveTag,Option.isSome_none,if_false] using hExact
    · intro I' h
      simp at h
    · exact hKeep3
  | some I' =>
    have hGood : atExit (nodeExit headOK) z=true := by simp [z,atWideHead,hI,moveTag,headOK]
    have hBad : atExit (nodeExit headFail) z=false := by simp [z,atWideHead,hI,moveTag,headFail]
    have hl' := (hFrame b (.inl le_rfl)).trans hl
    have hr' : v (b+1+C*mid.length)=marker := by rw [hLen,hFrame _ (.inr (by omega)),hr]
    obtain ⟨out,cnt,hCnt,hSecond,hJV,hSave'⟩ :=
      head_move_until dj (sel 0) (sel 3) (sel 5) (sel 4)
        (aside sel 4 5 (by decide)) (aside sel 3 5 (by decide)) x i mid J
        ((congrArg value hKeep0).trans hOne) ((congrArg value hKeep3).trans hj)
        ((congrArg value hKeep4).trans hNj)
    obtain ⟨bs,u,hb,hB,hY,hRows',hFR⟩ := hSecond.replay b v hl' hRows hr'
    rw [List.length_replicate,hLen] at hb
    change BoundedTrace N x (b+1+C*mid.length) _ _ at hB
    rw [hLen] at hB
    have hR : resumeConfig resume z=driveStart (wideSecondDriver sel dj) 0 i (b+1) v := rfl
    obtain ⟨hExact,hTrace⟩ := outcome_link_replay M N (nodeExit headOK) (nodeExit headFail)
      (nodeExit headDone) resume x (0 : Fin 1) hX' hS hGood hBad (hR.symm ▸ hY) (hR.symm ▸ hB)
    refine ⟨as++0::bs,u,out,?_,hTrace,?_,hRows',hSecond.live.width.trans hLen,?_,?_,
      (fun p h₁ h₃ h₅ => (hSave' p h₃ h₅).trans (hSave p h₁ h₅)),?_⟩
    · have A := ha.trans (Nat.mul_le_mul_right _ hSteps)
      have B := hb.trans (Nat.mul_le_mul_right _ hCnt)
      simp only [List.length_append,List.length_cons]
      omega
    · simpa only [wideHeadOutcome,hI] using hExact
    · intro I'' h
      exact (congrArg value (hSave' (sel 1) (aside sel 1 3 (by decide)) (aside sel 1 5 (by decide)))).trans (hIV I'' (hI.trans h))
    · exact hJV
    · intro k hk
      exact (hFR k (by simpa only [hLen] using hk)).trans (hFrame k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
