import P13.PhysicalInputRead.TwoTrackLink

/-! Composing fixed machines preserves the all-prefix work-space
contract, not just the unbounded acceptance relation. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

@[simp] theorem head_mapConfig {q r n : ℕ} (f : Fin q → Fin r) (p : Config q n) :
    head (mapConfig f p)=head p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

theorem BoundedTrace.append {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {p : Config q n} {u v : List (Fin c)} (hu : BoundedTrace m input k p u)
    (hv : BoundedTrace m input k (read (step m input) p u) v) :
    BoundedTrace m input k p (u++v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h (ih hv)

theorem BoundedTrace.mono {q c n k l : ℕ} {m : Source q c} {input : Fin n → Bool}
    {p : Config q n} {w : List (Fin c)} (hs : BoundedTrace m input k p w) (h : k≤l) :
    BoundedTrace m input l p w := by
  induction hs with
  | nil hp => exact .nil (hp.trans h)
  | cons hp _ ih => exact .cons (hp.trans h) ih

theorem BoundedTrace.initial_head_le {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {p : Config q n} {w : List (Fin c)} (hs : BoundedTrace m input k p w) : head p≤k := by
  cases hs with
  | nil h => exact h
  | cons h _ => exact h

theorem BeforeExit.link_trace {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    {p u : Config q n} {w : List (Fin c)} (h : BeforeExit M input exit p w u)
    (hs : BoundedTrace M input k p w) :
    BoundedTrace (link M N exit resume) input k (mapConfig leftPC p) w := by
  induction h with
  | nil p => exact .nil (by simpa using hs.initial_head_le)
  | @cons p a w u he _ ih =>
    cases hs with
    | cons hp hs =>
      refine .cons (by simpa using hp) ?_
      rw [link_first_step M N exit resume input p a he]
      exact ih hs

theorem FirstExit.before {q c n : ℕ} {M : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p u : Config q n} {w : List (Fin c)}
    (h : FirstExit M input exit p w u) : BeforeExit M input exit p w u := by
  induction h with
  | done _ => exact .nil _
  | more he _ ih => exact .cons he ih

theorem link_second_trace_iff {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool)
    (p : Config r n) (w : List (Fin c)) :
    BoundedTrace (link M N exit resume) input k (mapConfig rightPC p) w ↔
      BoundedTrace N input k p w := by
  induction w generalizing p with
  | nil =>
    constructor <;> intro h <;> exact .nil (by simpa using h.initial_head_le)
  | cons a w ih =>
    constructor
    · intro hs
      cases hs with
      | cons hp ht =>
        rw [link_second_step M N exit resume input] at ht
        exact .cons (by simpa using hp) ((ih _).mp ht)
    · intro hs
      cases hs with
      | cons hp ht =>
        refine .cons (by simpa using hp) ?_
        rw [link_second_step M N exit resume input]
        exact (ih _).mpr ht

theorem link_virtual_bounded_accepts_cases {q r c n k : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool) (p : Config q n) :
    (∃ w, BoundedTrace (link M N exit resume) input k (mapConfig leftPC p) w ∧
      read (step (link M N exit resume) input) (mapConfig leftPC p) w=none) ↔
      (∃ w, BeforeExit M input exit p w none ∧ BoundedTrace M input k p w) ∨
      (∃ u w, ∃ (_a : Fin c), ∃ v, FirstExit M input exit p w u ∧
        BoundedTrace M input k p w ∧ BoundedTrace N input k (resumeConfig resume u) v ∧
        read (step N input) (resumeConfig resume u) v=none) := by
  constructor
  · rintro ⟨w,hs,hw⟩
    induction w generalizing p with
    | nil =>
      have hp : p=none := (mapConfig_none leftPC p).mp hw
      subst p
      exact Or.inl ⟨[],.nil _,.nil (by simpa using hs.initial_head_le)⟩
    | cons a w ih =>
      cases hs with
      | cons h₀ hrest =>
        rw [read_cons] at hw
        have hp : head p≤k := by simpa using h₀
        cases he : atExit exit p with
        | false =>
          rw [link_first_step M N exit resume input _ _ he] at hw hrest
          rcases ih _ hrest hw with ⟨z,hz,hb⟩ | ⟨u,z,a',v,hz,hb,hv,hr⟩
          · exact Or.inl ⟨a::z,.cons he hz,.cons hp hb⟩
          · exact Or.inr ⟨u,a::z,a',v,.more he hz,.cons hp hb,hv,hr⟩
        | true =>
          rw [link_switch M N exit resume input p a he,link_second_replay,mapConfig_none] at hw
          rw [link_switch M N exit resume input p a he] at hrest
          exact Or.inr ⟨p,[],a,w,.done he,.nil hp,
            (link_second_trace_iff M N exit resume input _ _).mp hrest,hw⟩
  · rintro (⟨w,h,hs⟩ | ⟨u,w,a,v,h,hs,hv,hr⟩)
    · exact ⟨w,h.link_trace M N exit resume input hs,link_before_replay M N exit resume input h⟩
    · have hfirst := h.before.link_trace M N exit resume input hs
      refine ⟨w++a::v,hfirst.append ?_,?_⟩
      · rw [link_first_replay M N exit resume input h]
        apply BoundedTrace.cons
        · simpa [resumeConfig] using hv.initial_head_le
        · rw [link_switch M N exit resume input u a h.at_end]
          exact (link_second_trace_iff M N exit resume input _ _).mpr hv
      · rw [read_append,link_first_replay M N exit resume input h,read_cons,
          link_switch M N exit resume input u a h.at_end,link_second_replay,hr]
        rfl

theorem link_bounded_accepts_cases {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (exit : Fin q → Bool) (resume : Fin q → Fin r) (input : Fin n → Bool) (k : ℕ) :
    Accepts (compile (link M N exit resume)) input (2*k+1) ↔
      (∃ w, BeforeExit M input exit (initial M) w none ∧ BoundedTrace M input k (initial M) w) ∨
      (∃ u w, ∃ (_a : Fin c), ∃ v, FirstExit M input exit (initial M) w u ∧
        BoundedTrace M input k (initial M) w ∧ BoundedTrace N input k (resumeConfig resume u) v ∧
        read (step N input) (resumeConfig resume u) v=none) := by
  rw [bounded_compile_accepts_iff]
  exact link_virtual_bounded_accepts_cases M N exit resume input (initial M)

end P11.Complexity.WorkTape.TwoTrack
