import P11.TwoTrackWideLookup

/-! Concatenate two actual first-return invocations; only the second
component can signal the linked command's exit. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def rightExit {q r : ℕ} (exit : Fin r → Bool) (p : Fin (q+r)) : Bool :=
  match (finSumFinEquiv (m:=q) (n:=r)).symm p with
  | .inl _ => false
  | .inr x => exit x

@[simp] theorem rightExit_map_left {q r n : ℕ} (stop : Fin r → Bool)
    (p : Config q n) : atExit (rightExit (q:=q) stop) (mapConfig leftPC p)=false := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> simp [atExit,mapConfig,rightExit,leftPC]

@[simp] theorem rightExit_map_right {q r n : ℕ} (stop : Fin r → Bool)
    (p : Config r n) : atExit (rightExit (q:=q) stop) (mapConfig rightPC p)=atExit stop p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> simp [atExit,mapConfig,rightExit,rightPC]

theorem FirstExit.chain_first {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (out : Fin q → Bool) (resume : Fin q → Fin r) (stop : Fin r → Bool) (inp : Fin n → Bool)
    (a : Fin c) {p u : Config q n} {v : Config r n} {xs ys : List (Fin c)}
    (h : FirstExit M inp out p xs u)
    (h' : FirstExit N inp stop (resumeConfig resume u) ys v) :
    FirstExit (link M N out resume) inp (rightExit stop)
      (mapConfig leftPC p) (xs++a::ys) (mapConfig rightPC v) := by
  have hTail {q' : Config r n} {ws : List (Fin c)}
      (ht : FirstExit N inp stop q' ws v) :
      FirstExit (link M N out resume) inp (rightExit stop)
        (mapConfig rightPC q') ws (mapConfig rightPC v) := by
    clear h h'
    induction ht with
    | done hs => exact .done (by simpa only [rightExit_map_right] using hs)
    | more hs _ ih =>
      apply FirstExit.more (by simpa only [rightExit_map_right] using hs)
      rwa [link_second_step]
  induction h with
  | done hs =>
    apply FirstExit.more (rightExit_map_left _ _)
    rw [link_switch M N out resume inp _ _ hs]
    exact hTail h'
  | more hs _ ih =>
    apply FirstExit.more (rightExit_map_left _ _)
    rw [link_first_step M N out resume inp _ _ hs]
    exact ih h'

/-- Linking two choice-blind tables keeps the whole physical
subroutine independent of the caller's stream of choices. -/
theorem link_action_blind {q r c : ℕ} (M : Source q c) (N : Source r c)
    (stop : Fin q → Bool) (next : Fin q → Fin r)
    (hM : ∀ p x b a d, M.action p x b a=M.action p x b d)
    (hN : ∀ p x b a d, N.action p x b a=N.action p x b d) :
    ∀ p x b a d, (link M N stop next).action p x b a=(link M N stop next).action p x b d := by
  intro p x b a d
  simp only [link]
  split
  · rw [hM _ _ _ a d]
  · rw [hN _ _ _ a d]

theorem step_blind_of_action {q c n : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (hh : ∀ p x b a d, M.action p x b a=M.action p x b d) :
    ∀ p a d, step M inp p a=step M inp p d := by
  intro p a d
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  · simp only [step,hh s (readInput inp i) (t j) a d]

end P11.Complexity.WorkTape.TwoTrack
