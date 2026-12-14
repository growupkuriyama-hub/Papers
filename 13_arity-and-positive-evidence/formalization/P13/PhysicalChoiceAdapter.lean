import P13.PhysicalSerial

/-! Deterministic physical calls may be reused verbatim in a
nondeterministic binary-choice counting controller. Choices made
inside these calls neither change the answer nor add another exit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

def remapChoices {q c d : ℕ} (M : Source q c) (f : Fin d→Fin c) : Source q d :=
  ⟨M.initial,fun pc i t a => M.action pc i t (f a)⟩

theorem remap_step {q c d n : ℕ} (M : Source q c) (f : Fin d→Fin c) (x : Fin n→Bool)
    (p : Config q n) (a : Fin d) :
    TwoTrack.step (remapChoices M f) x p a=TwoTrack.step M x p (f a) := by
  rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl

theorem remap_first_exit {q c d n : ℕ} (M : Source q c) (f : Fin d→Fin c) (x : Fin n→Bool)
    (exit : Fin q→Bool) {p z : Config q n} (w : List (Fin d)) :
    FirstExit (remapChoices M f) x exit p w z ↔ FirstExit M x exit p (w.map f) z := by
  constructor
  · intro h
    induction h with
    | done h => exact .done h
    | @more p a as z hp _ ih =>
      exact .more hp (by rwa [←remap_step M f x])
  · induction w generalizing p with
    | nil => intro h; cases h with | done he => exact .done he
    | cons a w ih =>
      intro h
      cases h with
      | more hp h =>
        exact .more hp (by rw [remap_step]; exact ih h)

theorem remap_bounded {q c d n cap : ℕ} (M : Source q c) (f : Fin d→Fin c) (x : Fin n→Bool)
    {p : Config q n} (w : List (Fin d)) :
    BoundedTrace (remapChoices M f) x cap p w ↔ BoundedTrace M x cap p (w.map f) := by
  induction w generalizing p with
  | nil => exact ⟨fun h => .nil h.initial_head_le,fun h => .nil h.initial_head_le⟩
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | cons hp h => exact .cons hp (ih.mp (by rwa [←remap_step M f x]))
    · intro h
      cases h with
      | cons hp h => exact .cons hp (by rw [remap_step]; exact ih.mpr h)

theorem exact_single_exit {q n : ℕ} (M : Source q 1) (x : Fin n→Bool) (exit : Fin q→Bool)
    {p z : Config q n} {w : List (Fin 1)} (h : FirstExit M x exit p w z)
    {u : Config q n} {r : List (Fin 1)} (h' : FirstExit M x exit p r u) :
    z=u ∧ w.length=r.length := by
  induction h generalizing u r with
  | done he =>
    cases h' with
    | done _ => exact ⟨rfl,rfl⟩
    | more hpre _ => rw [he] at hpre; contradiction
  | @more p a w z hp _ ih =>
    cases h' with
    | done he => rw [he] at hp; contradiction
    | @more _ b r _ _ hTail =>
      have e : b=a := Subsingleton.elim ..
      subst b
      obtain ⟨hZ,hLen⟩ := ih hTail
      exact ⟨hZ,congrArg Nat.succ hLen⟩

theorem ones_replicate (w : List (Fin 1)) : w=List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg₂ List.cons (Subsingleton.elim ..) ih

theorem binary_call_replay {q n cap : ℕ} (M : Source q 1) (x : Fin n→Bool) (exit : Fin q→Bool)
    {p z : Config q n} {w : List (Fin 1)} (hE : FirstExit M x exit p w z)
    (hS : BoundedTrace M x cap p w) (choices : List (Fin 2)) (hLen : choices.length=w.length) :
    FirstExit (remapChoices M (fun (_ : Fin 2) => 0)) x exit p choices z ∧
      BoundedTrace (remapChoices M (fun (_ : Fin 2) => 0)) x cap p choices := by
  have hMap : choices.map (fun (_ : Fin 2) => (0 : Fin 1))=w := by
    rw [ones_replicate (choices.map _),ones_replicate w,List.length_map,hLen]
  rw [remap_first_exit,remap_bounded,hMap]
  exact ⟨hE,hS⟩

theorem binary_call_exact_return {q n : ℕ} (M : Source q 1) (x : Fin n→Bool) (exit : Fin q→Bool)
    {p z u : Config q n} {w : List (Fin 1)} {choices : List (Fin 2)}
    (hE : FirstExit M x exit p w z)
    (h' : FirstExit (remapChoices M (fun (_ : Fin 2) => 0)) x exit p choices u) :
    z=u ∧ w.length=choices.length := by
  rw [remap_first_exit] at h'
  simpa only [List.length_map] using exact_single_exit M x exit hE h'

end P13.Diagnostics.Indexed.PhysicalAdapter
