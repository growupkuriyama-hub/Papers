import P13.PhysicalOutcomeLink

/-! Restart a deterministic physical subroutine on a designated
first-exit tag. The restart changes only finite control, giving a
bounded restart theorem for scans without unrolling the controller. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack

def looping {q c : ℕ} (M : Source q c) (again : Fin q→Bool) : Source q c where
  initial := M.initial
  action p i b a := if again p then .next M.initial b .stay .stay else M.action p i b a

def restartAt {q c n : ℕ} (M : Source q c) : Config q n→Config q n :=
  mapConfig (fun _ => M.initial)

theorem looping_step_before {q c n : ℕ} (M : Source q c) (again : Fin q→Bool)
    (x : Fin n→Bool) (p : Config q n) (a : Fin c) (h : atExit again p=false) :
    TwoTrack.step (looping M again) x p a=TwoTrack.step M x p a := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  change again s=false at h
  simp [TwoTrack.step,looping,h]

theorem looping_restart_step {q c n : ℕ} (M : Source q c) (again : Fin q→Bool)
    (x : Fin n→Bool) (p : Config q n) (a : Fin c) (h : atExit again p=true) :
    TwoTrack.step (looping M again) x p a=restartAt M p := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · contradiction
  · contradiction
  change again s=true at h
  simp [TwoTrack.step,looping,h,restartAt,mapConfig,move,moveNat,Counter.put_same]

theorem looping_finish {q c n B : ℕ} (M : Source q c) (again stop : Fin q→Bool) (x : Fin n→Bool)
    {p u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x (fun p => again p || stop p) p as u)
    (hS : BoundedTrace M x B p as) (hu : atExit stop u=true) :
    FirstExit (looping M again) x stop p as u ∧ BoundedTrace (looping M again) x B p as := by
  induction h with
  | done => exact ⟨.done hu,.nil hS.initial_head_le⟩
  | @more p a ws u hp _ ih =>
    have h' := (atExit_disj again stop p).symm.trans hp
    cases hS with
    | cons hb ht =>
      obtain ⟨he,hs⟩ := ih ht hu
      refine ⟨.more (Bool.or_eq_false_iff.mp h').2 ?_,.cons hb ?_⟩
      · rwa [looping_step_before _ _ _ _ _ (Bool.or_eq_false_iff.mp h').1]
      · rwa [looping_step_before _ _ _ _ _ (Bool.or_eq_false_iff.mp h').1]

theorem looping_iteration {q c n B : ℕ} (M : Source q c) (again stop : Fin q→Bool) (x : Fin n→Bool)
    {p u z : Config q n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit M x (fun p => again p || stop p) p as u)
    (hS : BoundedTrace M x B p as) (hu : atExit again u=true) (hz : atExit stop u=false)
    (hNext : FirstExit (looping M again) x stop (restartAt M u) bs z)
    (hNextS : BoundedTrace (looping M again) x B (restartAt M u) bs) :
    FirstExit (looping M again) x stop p (as++a::bs) z ∧
      BoundedTrace (looping M again) x B p (as++a::bs) := by
  induction h with
  | @done p _ =>
    refine ⟨.more hz ?_,.cons hS.initial_head_le ?_⟩
    · rwa [looping_restart_step _ _ _ _ _ hu]
    · rwa [looping_restart_step _ _ _ _ _ hu]
  | @more p a' ws u hp _ ih =>
    have h' := (atExit_disj again stop p).symm.trans hp
    cases hS with
    | cons hb ht =>
      obtain ⟨he,hs⟩ := ih ht hu hz hNext hNextS
      refine ⟨.more (Bool.or_eq_false_iff.mp h').2 ?_,.cons hb ?_⟩
      · rwa [looping_step_before _ _ _ _ _ (Bool.or_eq_false_iff.mp h').1]
      · rwa [looping_step_before _ _ _ _ _ (Bool.or_eq_false_iff.mp h').1]

end P13.Diagnostics.Indexed.PhysicalAdapter
