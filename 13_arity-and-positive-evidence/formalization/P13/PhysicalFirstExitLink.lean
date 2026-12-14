import P13.PhysicalTableRead.TwoTrackWideLookup

/-! The stopping condition of a linked bank command is the second
component's actual first exit. This distinguishes a callable
physical routine from a padded trace that merely visits a state. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

def secondExit {q r : ℕ} (f : Fin r→Bool) (s : Fin (q+r)) : Bool :=
  match finSumFinEquiv.symm s with
  | .inl _ => false
  | .inr p => f p

theorem exit_left_false {q r n : ℕ} (f : Fin r→Bool) (s : Config q n) :
    atExit (secondExit f) (mapConfig leftPC s)=false := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,mapConfig,leftPC,secondExit]

theorem exit_right_exact {q r n : ℕ} (f : Fin r→Bool) (s : Config r n) :
    atExit (secondExit (q:=q) f) (mapConfig rightPC s)=atExit f s := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,mapConfig,rightPC,secondExit]

theorem right_first_exit {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p u : Config r n} {as : List (Fin c)} (H : FirstExit N x g p as u) :
    FirstExit (link M N f resume) x (secondExit g) (mapConfig rightPC p) as (mapConfig rightPC u) := by
  induction H with
  | done hp => exact .done (by rwa [exit_right_exact])
  | @more p a ws t hp _ ih =>
    apply FirstExit.more (by rwa [exit_right_exact])
    rw [link_second_step]
    exact ih

theorem linked_first_exit {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f : Fin q→Bool) (g : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p s : Config q n} {u : Config r n} {as bs : List (Fin c)} (a : Fin c)
    (H : FirstExit M x f p as s) (J : FirstExit N x g (resumeConfig resume s) bs u) :
    FirstExit (link M N f resume) x (secondExit g) (mapConfig leftPC p) (as++a::bs) (mapConfig rightPC u) := by
  induction H with
  | @done p hp =>
    apply FirstExit.more (exit_left_false g p)
    rw [link_switch M N f resume x p a hp]
    exact right_first_exit M N f g resume x J
  | @more p c ws s hp _ ih =>
    apply FirstExit.more (exit_left_false g p)
    rw [link_first_step M N f resume x p c hp]
    exact ih J

end P13.Diagnostics.Indexed.PhysicalAdapter
