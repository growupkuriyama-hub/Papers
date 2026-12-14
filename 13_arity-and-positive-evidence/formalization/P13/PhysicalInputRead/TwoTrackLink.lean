import P13.PhysicalInputRead.TwoTrackSpace

/-! Link two fixed-control programs without copying their tape.
A first-exit trace, not an arbitrarily padded terminal trace, supplies
the verified handoff to the second component. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def leftPC {q r : ℕ} (p : Fin q) : Fin (q+r) := finSumFinEquiv (.inl p)
def rightPC {q r : ℕ} (p : Fin r) : Fin (q+r) := finSumFinEquiv (.inr p)

def mapOp {q r : ℕ} (f : Fin q → Fin r) : Op q → Op r
  | .accept => .accept
  | .reject => .reject
  | .next p b di dj => .next (f p) b di dj

def mapConfig {q r n : ℕ} (f : Fin q → Fin r) : Config q n → Config r n
  | none => none
  | some none => some none
  | some (some (p,i,j,t)) => some (some (f p,i,j,t))

def atExit {q n : ℕ} (exit : Fin q → Bool) : Config q n → Bool
  | some (some (p,_,_,_)) => exit p
  | _ => false

/-- The exit map passes a result held in the first component's control
to the second one. The handoff changes neither head nor tape. -/
def link {q r c : ℕ} (first : Source q c) (second : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) : Source (q+r) c where
  initial := leftPC first.initial
  action p i b a :=
    match finSumFinEquiv.symm p with
    | .inl x => if exit x then .next (rightPC (resume x)) b .stay .stay
      else mapOp leftPC (first.action x i b a)
    | .inr y => mapOp rightPC (second.action y i b a)

private theorem step_map_at {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f : Fin q → Fin r) (input : Fin n → Bool)
    (s : Fin q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (a : Fin c)
    (ha : N.action (f s) (readInput input i) (t j) a =
        mapOp f (M.action s (readInput input i) (t j) a)) :
    step N input (mapConfig f (some (some (s,i,j,t)))) a =
      mapConfig f (step M input (some (some (s,i,j,t))) a) := by
  simp only [step,mapConfig,ha]
  cases M.action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next p b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj]

theorem link_first_step {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config q n) (a : Fin c) (h : atExit exit p=false) :
    step (link M N exit resume) input (mapConfig leftPC p) a =
      mapConfig leftPC (step M input p a) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  apply step_map_at
  change exit s=false at h
  simp [link,leftPC,Equiv.symm_apply_apply,h]

theorem link_second_step {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config r n) (a : Fin c) :
    step (link M N exit resume) input (mapConfig rightPC p) a =
      mapConfig rightPC (step N input p a) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  apply step_map_at
  simp [link,rightPC,Equiv.symm_apply_apply]

def resumeConfig {q r n : ℕ} (f : Fin q → Fin r) (p : Config q n) : Config r n :=
  mapConfig f p

theorem link_switch {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config q n) (a : Fin c) (h : atExit exit p=true) :
    step (link M N exit resume) input (mapConfig leftPC p) a =
      mapConfig rightPC (resumeConfig resume p) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · simp [atExit] at h
  · simp [atExit] at h
  change exit s=true at h
  have hput : put t j (t j)=t := by
    funext k
    by_cases he : k=j <;> simp [put,he]
  simp [step,link,leftPC,mapConfig,resumeConfig,h,move,moveNat,hput]

/-- Only the final state is an exit. This guards against replaying extra
padding steps after the first component is already done. -/
inductive FirstExit {q c n : ℕ} (M : Source q c) (input : Fin n → Bool)
    (exit : Fin q → Bool) : Config q n → List (Fin c) → Config q n → Prop
  | done {p} : atExit exit p=true → FirstExit M input exit p [] p
  | more {p a w u} : atExit exit p=false →
      FirstExit M input exit (step M input p a) w u → FirstExit M input exit p (a::w) u

theorem FirstExit.at_end {q c n : ℕ} {M : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p u : Config q n} {w : List (Fin c)}
    (h : FirstExit M input exit p w u) : atExit exit u=true := by
  induction h with
  | done h => exact h
  | more _ _ ih => exact ih

private theorem read_stable {q c n : ℕ} {M : Source q c} {input : Fin n → Bool}
    (p : Config q n) (hs : ∀ a, step M input p a=p) (w : List (Fin c)) :
    read (step M input) p w=p := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [read_cons,hs,ih]

theorem first_exit_of_completed {q c n : ℕ} (M : Source q c) (input : Fin n → Bool)
    (exit : Fin q → Bool) (stable : ∀ p a, atExit exit p=true → step M input p a=p)
    (p : Config q n) (w : List (Fin c)) (hw : atExit exit (read (step M input) p w)=true) :
    ∃ v, v.length≤w.length ∧ FirstExit M input exit p v (read (step M input) p w) := by
  induction w generalizing p with
  | nil => exact ⟨[],le_rfl,.done hw⟩
  | cons a w ih =>
    cases he : atExit exit p with
    | true =>
      rw [read_stable p (fun a => stable p a he)]
      exact ⟨[],Nat.zero_le _,.done he⟩
    | false =>
      obtain ⟨v,hv,hu⟩ := ih (step M input p a) hw
      exact ⟨a::v,Nat.succ_le_succ hv,.more he hu⟩

theorem link_first_replay {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    {p u : Config q n} {w : List (Fin c)} (h : FirstExit M input exit p w u) :
    read (step (link M N exit resume) input) (mapConfig leftPC p) w = mapConfig leftPC u := by
  induction h with
  | done => rfl
  | more hf _ ih => rw [read_cons,link_first_step M N exit resume input _ _ hf,ih]

theorem link_second_replay {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config r n) (w : List (Fin c)) :
    read (step (link M N exit resume) input) (mapConfig rightPC p) w =
      mapConfig rightPC (read (step N input) p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => rw [read_cons,link_second_step,ih]; rfl

theorem linked_binary_replay {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    {p u : Config q n} {w : List (Fin c)} (h : FirstExit M input exit p w u) (a : Fin c)
    (v : List (Fin c)) :
    read (unboundedStep (compile (link M N exit resume)) input) (encode (mapConfig leftPC p))
      (expand (w++a::v)) =
        encode (mapConfig rightPC (read (step N input) (resumeConfig resume u) v)) := by
  rw [read_expand,read_append,link_first_replay M N exit resume input h,read_cons,
    link_switch M N exit resume input u a h.at_end,link_second_replay]


/-- A trace that has not crossed a component handoff. The endpoint is
unrestricted; in particular, an ordinary accept remains distinguishable
from a call return. -/
inductive BeforeExit {q c n : ℕ} (M : Source q c) (input : Fin n → Bool)
    (exit : Fin q → Bool) : Config q n → List (Fin c) → Config q n → Prop
  | nil (p) : BeforeExit M input exit p [] p
  | cons {p a w u} : atExit exit p=false →
      BeforeExit M input exit (step M input p a) w u → BeforeExit M input exit p (a::w) u

theorem BeforeExit.replay {q c n : ℕ} {M : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p u : Config q n} {w : List (Fin c)}
    (h : BeforeExit M input exit p w u) : read (step M input) p w=u := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem link_before_replay {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    {p u : Config q n} {w : List (Fin c)} (h : BeforeExit M input exit p w u) :
    read (step (link M N exit resume) input) (mapConfig leftPC p) w = mapConfig leftPC u := by
  induction h with
  | nil => rfl
  | cons hf _ ih => rw [read_cons,link_first_step M N exit resume input _ _ hf,ih]

@[simp] theorem mapConfig_none {q r n : ℕ} (f : Fin q → Fin r) (p : Config q n) :
    mapConfig f p=none ↔ p=none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> simp [mapConfig]

/-- The converse covers all physical choice words after packet
extraction. There are only two ways to accept: directly before the
handoff, or through a first exit followed by acceptance of the caller. -/
theorem link_accepts_cases {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool) (p : Config q n) :
    Reach (unboundedStep (compile (link M N exit resume)) input) (encode (mapConfig leftPC p)) none ↔
      (∃ w, BeforeExit M input exit p w none) ∨
      (∃ u w, ∃ (_a : Fin c), ∃ v, FirstExit M input exit p w u ∧
        read (step N input) (resumeConfig resume u) v=none) := by
  rw [binary_reach_accept]
  constructor
  · rintro ⟨w,hw⟩
    induction w generalizing p with
    | nil =>
      have hp : p=none := (mapConfig_none leftPC p).mp hw
      subst p
      exact Or.inl ⟨[],.nil _⟩
    | cons a w ih =>
      rw [read_cons] at hw
      cases he : atExit exit p with
      | false =>
        rw [link_first_step M N exit resume input p a he] at hw
        rcases ih _ hw with ⟨v,hv⟩ | ⟨u,z,a',v,hz,hv⟩
        · exact Or.inl ⟨a::v,.cons he hv⟩
        · exact Or.inr ⟨u,a::z,a',v,.more he hz,hv⟩
      | true =>
        rw [link_switch M N exit resume input p a he,link_second_replay,mapConfig_none] at hw
        exact Or.inr ⟨p,[],a,w,.done he,hw⟩
  · rintro (⟨w,h⟩ | ⟨u,w,a,v,h,hv⟩)
    · exact ⟨w,link_before_replay M N exit resume input h⟩
    · refine ⟨w++a::v,?_⟩
      rw [read_append,link_first_replay M N exit resume input h,read_cons,
        link_switch M N exit resume input u a h.at_end,link_second_replay,hv]
      rfl

theorem FirstExit.unique_end {q c n : ℕ} [Subsingleton (Fin c)] {M : Source q c}
    {input : Fin n → Bool} {exit : Fin q → Bool} {p u v : Config q n} {a b : List (Fin c)}
    (ha : FirstExit M input exit p a u) (hb : FirstExit M input exit p b v) : u=v := by
  induction ha generalizing b v with
  | done he =>
    cases hb with
    | done => rfl
    | more he' => rw [he] at he'; contradiction
  | @more p a w u he h ih =>
    cases hb with
    | done he' => rw [he] at he'; contradiction
    | @more _ a' w' _ he' h' =>
      have hh : a'=a := Subsingleton.elim _ _
      subst a'
      exact ih h'

end P11.Complexity.WorkTape.TwoTrack
