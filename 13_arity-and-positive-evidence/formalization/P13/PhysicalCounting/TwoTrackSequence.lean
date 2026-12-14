import P13.PhysicalTableRead.TwoTrackBoundedLink

/-! Sequential first-exit composition. A linked wrapper returns only
when its second component returns. First-component output is an
internal handoff, not an outer return. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def finalExit {q r : ℕ} (exit : Fin r → Bool) (p : Fin (q+r)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr u => exit u

@[simp] theorem finalExit_left {q r n : ℕ} (exit : Fin r → Bool) (p : Config q n) :
    atExit (finalExit exit) (mapConfig leftPC p)=false := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp [mapConfig,atExit,finalExit,leftPC]

@[simp] theorem finalExit_right {q r n : ℕ} (exit : Fin r → Bool) (p : Config r n) :
    atExit (finalExit exit) (mapConfig (rightPC (q:=q)) p)=atExit exit p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp [mapConfig,atExit,finalExit,rightPC]

theorem FirstExit.sequential {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (exit₁ : Fin q → Bool) (exit₂ : Fin r → Bool) (resume : Fin q → Fin r)
    (input : Fin n → Bool) (a : Fin c) {p u : Config q n} {v : Config r n}
    {as bs : List (Fin c)} (h₁ : FirstExit M input exit₁ p as u)
    (h₂ : FirstExit N input exit₂ (resumeConfig resume u) bs v)
    (hs₁ : BoundedTrace M input k p as)
    (hs₂ : BoundedTrace N input k (resumeConfig resume u) bs) :
    FirstExit (link M N exit₁ resume) input (finalExit exit₂)
      (mapConfig leftPC p) (as++a::bs) (mapConfig rightPC v) ∧
    BoundedTrace (link M N exit₁ resume) input k (mapConfig leftPC p) (as++a::bs) := by
  have appendRight {p' v' : Config r n} {zs : List (Fin c)}
      (h : FirstExit N input exit₂ p' zs v') :
      FirstExit (link M N exit₁ resume) input (finalExit exit₂) (mapConfig rightPC p') zs
        (mapConfig rightPC v') := by
    induction h with
    | done h => exact .done (by simpa using h)
    | @more p a w u he _ ih =>
      apply FirstExit.more (by simpa using he)
      rw [link_second_step]
      exact ih
  have base : FirstExit (link M N exit₁ resume) input (finalExit exit₂)
      (mapConfig leftPC u) (a::bs) (mapConfig rightPC v) := by
    apply FirstExit.more (finalExit_left exit₂ u)
    rw [link_switch M N exit₁ resume input u a h₁.at_end]
    exact appendRight h₂
  have addLeft {p' u' : Config q n} {zs : List (Fin c)}
      (h : FirstExit M input exit₁ p' zs u')
      (after : FirstExit (link M N exit₁ resume) input (finalExit exit₂)
         (mapConfig leftPC u') (a::bs) (mapConfig rightPC v)) :
      FirstExit (link M N exit₁ resume) input (finalExit exit₂)
        (mapConfig leftPC p') (zs++a::bs) (mapConfig rightPC v) := by
    induction h with
    | done => exact after
    | @more p a z u he _ ih =>
      apply FirstExit.more (finalExit_left exit₂ p)
      rw [link_first_step M N exit₁ resume input p a he]
      exact ih after
  have hs := h₁.before.link_trace M N exit₁ resume input hs₁
  refine ⟨addLeft h₁ base,hs.append ?_⟩
  rw [link_first_replay M N exit₁ resume input h₁]
  apply BoundedTrace.cons (by simpa [resumeConfig] using hs₂.initial_head_le)
  rw [link_switch M N exit₁ resume input u a h₁.at_end]
  exact (link_second_trace_iff M N exit₁ resume input _ _).mpr hs₂

end P11.Complexity.WorkTape.TwoTrack
