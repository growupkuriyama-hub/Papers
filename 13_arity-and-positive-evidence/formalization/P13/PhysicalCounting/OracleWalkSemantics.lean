import P13.IndexedCountingRequests

/-! Indexed semantics of the four-site countdown controller. The
branch choice is consumed only at selection, while comparison
and the actual counted move are deterministic stages. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.Complexity.IndexedMachine
open P13.Diagnostics.Indexed

inductive WalkSite (Q : Type*)
  | count (goal current : Q) (remaining : ℕ)
  | choose (goal current : Q) (remaining : ℕ)
  | move (goal current guessed : Q) (remaining : ℕ)
  | finish (goal current : Q)

def exactWalkController {Q : Type*} [DecidableEq Q] (d : Q→Q→Q) : Code (WalkSite Q) Q Unit
  | .count g p 0,_ => some (.inl (.finish g p))
  | .count g p (f+1),_ => some (.inl (.choose g p (f+1)))
  | .choose g p f,a => some (.inl (.move g p a f))
  | .move _ _ _ 0,_ => none
  | .move g p a (f+1),_ => some (.inl (.count g (d p a) f))
  | .finish g p,_ => if p=g then some (.inr ()) else none

private theorem unit_fixed_step {Q A : Type*} [Nonempty A] (M : Code Q A Unit) {s t : Q}
    (h : ∀ a,M s a=some (.inl t)) : Run M s () ↔ Run M t () := by
  constructor
  · intro hr
    cases hr with
    | halt hh => rw [h] at hh; cases hh
    | step hh hR => rw [h] at hh; cases hh; exact hR
  · intro hR
    exact .step (h (Classical.choice inferInstance)) hR

private theorem walk_choose_step {Q : Type*} [DecidableEq Q] (d : Q→Q→Q) (g p : Q) (f : ℕ) :
    Run (exactWalkController d) (.choose g p f) () ↔
      ∃ a,Run (exactWalkController d) (.move g p a f) () := by
  constructor
  · intro h
    cases h with
    | halt he => simp [exactWalkController] at he
    | @step _ a _ _ he h =>
      injection he with he'
      cases he'
      exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact .step (a:=a) rfl h

private theorem walk_finish_exact {Q : Type*} [DecidableEq Q] (d : Q→Q→Q) (g p : Q) :
    Run (exactWalkController d) (.finish g p) () ↔ p=g := by
  constructor
  · intro h
    cases h with
    | halt he =>
      by_contra hn
      simp [exactWalkController,hn] at he
    | step he h =>
      by_cases hp : p=g <;> simp [exactWalkController,hp] at he
  · intro hp; subst p
    exact .halt (a:=g) (by simp [exactWalkController])

inductive ExactMoves {Q : Type*} (d : Q→Q→Q) (goal : Q) : ℕ→Q→Prop
  | stop : ExactMoves d goal 0 goal
  | step {k p} (a : Q) : ExactMoves d goal k (d p a)→ExactMoves d goal (k+1) p

theorem countdown_controller_exact {Q : Type*} [DecidableEq Q] (d : Q→Q→Q) (goal p : Q) (n : ℕ) :
    Run (exactWalkController d) (.count goal p n) () ↔ ExactMoves d goal n p := by
  letI : Nonempty Q := ⟨goal⟩
  induction n generalizing p with
  | zero =>
    rw [unit_fixed_step (t:=.finish goal p) (exactWalkController d) (fun _ => rfl),walk_finish_exact]
    exact ⟨fun he => he.symm ▸ .stop,fun h => by cases h; rfl⟩
  | succ n ih =>
    rw [unit_fixed_step (t:=.choose goal p (n+1)) (exactWalkController d) (fun _ => rfl),walk_choose_step]
    constructor
    · rintro ⟨a,h⟩
      rw [unit_fixed_step (t:=.count goal (d p a) n) (exactWalkController d) (fun _ => rfl)] at h
      exact .step a ((ih _).mp h)
    · intro h
      cases h with
      | step a ha =>
        refine ⟨a,?_⟩
        rw [unit_fixed_step (t:=.count goal (d p a) n) (exactWalkController d) (fun _ => rfl)]
        exact (ih _).mpr ha

theorem exact_moves_to_walk {Q : Type*} (d : Q→Q→Q) {g p : Q} {n : ℕ}
    (h : ExactMoves d g n p) : Walk d g n p := by
  induction h with
  | stop => exact .stop 0
  | step a _ ih => exact .move a ih

theorem walk_to_exact_moves {Q : Type*} (d : Q→Q→Q) (hs : ∀ x,d x x=x) {g p : Q} {n : ℕ}
    (h : Walk d g n p) : ExactMoves d g n p := by
  induction h with
  | stop n =>
    induction n with
    | zero => exact .stop
    | succ n ih => exact .step g ((hs g).symm ▸ ih)
  | move a _ ih => exact .step a ih

theorem oracle_countdown_walk_exact {v : ℕ} (e : Fin v→Fin v→Bool) (g p : Fin v) (n : ℕ) :
    Run (exactWalkController (adjacencyStep e)) (.count g p n) () ↔ Walk (adjacencyStep e) g n p := by
  rw [countdown_controller_exact]
  have hStay (x : Fin v) : adjacencyStep e x x=x := by simp [adjacencyStep]
  exact ⟨exact_moves_to_walk _,walk_to_exact_moves _ hStay⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
