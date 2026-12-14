import P13.PhysicalControlFrames

/-! A deterministic physical callee can be reused by a
nondeterministic caller. Its instruction and exit witness are
independent of the caller's choice symbols. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack

def choiceLift {q : ℕ} (c : ℕ) (M : Source q 1) : Source q c :=
  ⟨M.initial,fun p i b _ => M.action p i b 0⟩

theorem choiceLift_step {q c n : ℕ} (M : Source q 1) (x : Fin n→Bool)
    (s : Config q n) (a : Fin 1) (b : Fin c) :
    TwoTrack.step (choiceLift c M) x s b=TwoTrack.step M x s a := by
  have he : a=0 := Subsingleton.elim _ _
  subst a
  rcases s with _|(_|⟨p,i,j,t⟩) <;> rfl

theorem choiceLift_trace {q c n B : ℕ} (M : Source q 1) (x : Fin n→Bool) (a : Fin c)
    {p : Config q n} {as : List (Fin 1)} (h : BoundedTrace M x B p as) :
    BoundedTrace (choiceLift c M) x B p (as.map (fun _ => a)) := by
  induction h with
  | nil hp => exact .nil hp
  | @cons p b bs hp _ ih =>
    apply BoundedTrace.cons hp
    rw [choiceLift_step M x p b a]
    exact ih

theorem choiceLift_first {q c n : ℕ} (M : Source q 1) (x : Fin n→Bool) (a : Fin c)
    (g : Fin q→Bool) {p z : Config q n} {as : List (Fin 1)} (h : FirstExit M x g p as z) :
    FirstExit (choiceLift c M) x g p (as.map (fun _ => a)) z := by
  induction h with
  | done hp => exact .done hp
  | @more p b bs z hp _ ih =>
    apply FirstExit.more hp
    rw [choiceLift_step M x p b a]
    exact ih

end P13.Diagnostics.Indexed.PhysicalAdapter
