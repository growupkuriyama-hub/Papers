import P13.PhysicalTableRead.TwoTrackBoundedLink

/-! Call a deterministic machine from a nondeterministic controller.
The caller is entered at the unique first exit. Padding choices
during the call cannot change its result or accept early. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def singleChoice {q : ℕ} (m : Source q 1) (c : ℕ) : Source q c :=
  ⟨m.initial,fun p x b _ => m.action p x b 0⟩

@[simp] theorem singleChoice_step {q c n : ℕ} (m : Source q 1) (input : Fin n → Bool)
    (p : Config q n) (a : Fin c) :
    step (singleChoice m c) input p a=step m input p 0 := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

theorem FirstExit.singleChoice {q c n k : ℕ} {m : Source q 1} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p u : Config q n} {as : List (Fin 1)}
    (h : FirstExit m input exit p as u) (hs : BoundedTrace m input k p as) (a : Fin c) :
    FirstExit (TwoTrack.singleChoice m c) input exit p (List.replicate as.length a) u ∧
      BoundedTrace (TwoTrack.singleChoice m c) input k p (List.replicate as.length a) := by
  induction h with
  | done he => exact ⟨.done he,.nil hs.initial_head_le⟩
  | @more p x as u hp _ ih =>
    cases hs with
    | cons hh hs =>
      have hx : x=0 := Subsingleton.elim _ _
      subst x
      obtain ⟨he,hb⟩ := ih hs
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.more hp (by simpa only [singleChoice_step] using he),
        .cons hh (by simpa only [singleChoice_step] using hb)⟩

theorem FirstExit.not_start_accepted {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p u : Config q n} {as : List (Fin c)}
    (h : FirstExit m input exit p as u) : p≠none := by
  induction h with
  | done he => intro hp; subst hp; cases he
  | more _ _ ih => intro hp; subst hp; exact ih rfl

theorem FirstExit.same_result {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    (blind : ∀ p (a b : Fin c), step m input p a=step m input p b)
    {exit : Fin q → Bool} {p t u : Config q n} {as bs : List (Fin c)}
    (ha : FirstExit m input exit p as t) (hb : FirstExit m input exit p bs u) : t=u := by
  induction ha generalizing bs u with
  | done he =>
    cases hb with
    | done => rfl
    | more hf _ => rw [he] at hf; contradiction
  | @more p a as t he _ ih =>
    cases hb with
    | done hf => rw [he] at hf; contradiction
    | @more _ b _ _ _ hb =>
      rw [blind p b a] at hb
      exact ih hb

theorem FirstExit.before_not_accepted {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    (blind : ∀ p (a b : Fin c), step m input p a=step m input p b)
    {exit : Fin q → Bool} {p u t : Config q n} {as bs : List (Fin c)}
    (ha : FirstExit m input exit p as u) (hb : BeforeExit m input exit p bs t) : t≠none := by
  induction hb generalizing as u with
  | nil => exact ha.not_start_accepted
  | @cons p b bs _ hf _ ih =>
    cases ha with
    | done he => rw [he] at hf; contradiction
    | @more _ a as u _ ha =>
      rw [blind p a b] at ha
      exact ih ha

/-- A genuine bounded first exit of a deterministic callee suffices
for the exact continuation contract, even if the surrounding machine
takes arbitrary physical choices. The virtual start need not be the
initial blank configuration. -/
theorem compiled_deterministic_call_iff {q r c n k : ℕ}
    (M : Source q 1) (N : Source r c) (exit : Fin q → Bool) (resume : Fin q → Fin r)
    (input : Fin n → Bool) (a : Fin c) {p u : Config q n} {as : List (Fin 1)}
    (h : FirstExit M input exit p as u) (hs : BoundedTrace M input k p as) :
    let L := compile (link (singleChoice M c) N exit resume)
    let start := encode (mapConfig leftPC p)
    (∃ w, Within L input (2*k+1) start w ∧ read (unboundedStep L input) start w=none) ↔
    (∃ w, BoundedTrace N input k (resumeConfig resume u) w ∧
      read (step N input) (resumeConfig resume u) w=none) := by
  obtain ⟨h₀,hs₀⟩ := h.singleChoice hs a
  have hb : ∀ p (a b : Fin c), step (singleChoice M c) input p a=step (singleChoice M c) input p b :=
    fun p a b => by simp only [singleChoice_step]
  dsimp only
  rw [bounded_compile_from_iff,link_virtual_bounded_accepts_cases]
  constructor
  · rintro (⟨_,hh,_⟩ | ⟨u',_,_,w,he,_,hw,hr⟩)
    · exact (h₀.before_not_accepted hb hh rfl).elim
    · rw [he.same_result hb h₀] at hw hr
      exact ⟨w,hw,hr⟩
  · rintro ⟨w,hw,hr⟩
    exact Or.inr ⟨u,_,a,w,h₀,hs₀,hw,hr⟩

end P11.Complexity.WorkTape.TwoTrack
