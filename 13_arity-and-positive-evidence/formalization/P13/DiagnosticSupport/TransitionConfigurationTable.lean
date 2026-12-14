import P13.DiagnosticSupport.TransitionConfigurations

/-! A local predicate for entries of the configuration graph, and the
connection to the inductive counting verifier for the positive side. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Config

open Relation
variable {Q A : Type*} {B : ℕ} [DecidableEq Q] [DecidableEq A]

instance ticketValidDec (t : Ticket Q A) : Decidable t.Valid :=
  inferInstanceAs (Decidable (t.pair.1 ≠ t.pair.2 ∧ t.a ≠ t.b))

instance vertexEq : DecidableEq (Vertex Q A B) := by
  let dt : DecidableEq (Ticket Q A) := inferInstance
  let dq : DecidableEq ((Q × Q) × Fin (B+1)) := inferInstance
  exact @Option.instDecidableEq _ (@Option.instDecidableEq _
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ dt dq)))

instance outerVertexEq : DecidableEq (Option (Vertex Q A B)) :=
  @Option.instDecidableEq _ vertexEq

def enabled (d : Q → A → Q) (L : List A) : Vertex Q A B → Vertex Q A B → Bool
  | some none, some (some (j,s,y,g)) =>
    decide (s.Valid ∧ j=0 ∧ y=pairStep d s.pair s.a ∧ g=full B)
  | some (some (i,t,x,_)), none =>
    decide (i=2 ∧ x=t.diag)
  | some (some (i,t,x,f)), some (some (j,s,y,g)) =>
    decide (s=t) &&
      ((decide (j=i ∧ g.val+1=f.val) && L.any (fun a => decide (pairStep d x a = y))) ||
        (decide (i=0 ∧ j=1 ∧ x=t.pair ∧ y=pairStep d t.pair t.b ∧ g=full B) ||
         decide (i=1 ∧ j=2 ∧ x=t.pair ∧ y=t.pair ∧ g=full B)))
  | _, _ => false

theorem enabled_iff (d : Q → A → Q) (L : List A) (hL : ∀ a, a ∈ L)
    (p q : Vertex Q A B) : enabled d L p q = true ↔ Edge d B p q := by
  constructor
  · intro h
    rcases p with _ | (_ | ⟨i,t,x,f⟩)
    · cases q <;> simp [enabled] at h
    · rcases q with _ | (_ | ⟨j,s,y,g⟩)
      · simp [enabled] at h
      · simp [enabled] at h
      · simp only [enabled,decide_eq_true_eq] at h
        obtain ⟨hs,rfl,rfl,rfl⟩ := h
        exact Edge.begin s hs
    · rcases q with _ | (_ | ⟨j,s,y,g⟩)
      · simp only [enabled,decide_eq_true_eq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact Edge.third
      · simp [enabled] at h
      · simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
        obtain ⟨rfl,h⟩ := h
        rcases h with ⟨⟨rfl,he⟩,a,_,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
        · exact Edge.read a he
        · exact Edge.first
        · exact Edge.second
  · intro h
    cases h with
    | begin s hs => simp [enabled,start,running,hs]
    | @read i t x f g a hf =>
      simp only [enabled,running,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]
      exact ⟨trivial,Or.inl ⟨⟨trivial,hf⟩,a,hL a,rfl⟩⟩
    | first =>
      simp only [enabled,running,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨trivial,Or.inr (Or.inl ⟨trivial,trivial,trivial,trivial,trivial⟩)⟩
    | second =>
      simp only [enabled,running,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨trivial,Or.inr (Or.inr ⟨trivial,trivial,trivial,trivial,trivial⟩)⟩
    | third =>
      simp only [enabled,running,accept,decide_eq_true_eq]
      exact ⟨trivial,trivial⟩

/-- Name a proposed destination as the next letter. A bad proposal
falls into a fresh absorbing sink and cannot fake an accepting path. -/
def follow (d : Q → A → Q) (L : List A) : Option (Vertex Q A B) → Vertex Q A B →
    Option (Vertex Q A B)
  | none, _ => none
  | some p, q => if enabled d L p q then some q else none

@[simp] theorem read_sink (d : Q → A → Q) (L : List A) (w : List (Vertex Q A B)) :
    LabelledGraph.read (follow d L) none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem follows_iff (d : Q → A → Q) (L : List A) (hL : ∀ a, a ∈ L)
    (p q : Vertex Q A B) :
    Reach (follow d L) (some p) (some q) ↔ ReflTransGen (Edge d B) p q := by
  constructor
  · rintro ⟨w,hw⟩
    induction w generalizing p with
    | nil =>
      change some p = some q at hw
      cases Option.some.inj hw
      exact .refl
    | cons x w ih =>
      rw [read_cons] at hw
      by_cases h : enabled d L p x = true
      · change LabelledGraph.read (follow d L) (if enabled d L p x then some x else none) w =
          some q at hw
        simp only [h,if_true] at hw
        exact ReflTransGen.head ((enabled_iff d L hL _ _).mp h) (ih x hw)
      · change LabelledGraph.read (follow d L) (if enabled d L p x then some x else none) w =
          some q at hw
        rw [if_neg h,read_sink] at hw
        contradiction
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | @tail x y _ hb ih =>
      apply ih.trans
      refine ⟨[y],?_⟩
      change (if enabled d L x y then some y else none) = some y
      rw [if_pos ((enabled_iff d L hL _ _).mpr hb)]

def followArc (d : Q → A → Q) (L : List A) :
    Option (Vertex Q A B) → Option (Vertex Q A B) → Bool
  | _, none => true
  | none, some _ => false
  | some p, some q => enabled d L p q

theorem followArc_iff (d : Q → A → Q) (L : List A) (p q : Option (Vertex Q A B)) :
    followArc d L p q = true ↔ HasArc (follow d L) p q := by
  cases p with
  | none =>
    cases q with
    | none => exact ⟨fun _ => ⟨start,rfl⟩,fun _ => rfl⟩
    | some q => simp [followArc,HasArc,follow]
  | some p =>
    cases q with
    | none =>
      refine ⟨fun _ => ⟨start,?_⟩,fun _ => rfl⟩
      rcases p with _ | (_ | _) <;> rfl
    | some q =>
      constructor
      · intro h
        change enabled d L p q = true at h
        exact ⟨q,by change (if enabled d L p q then some q else none) = some q; rw [if_pos h]⟩
      · rintro ⟨v,hv⟩
        change (if enabled d L p v then some v else none) = some q at hv
        split at hv
        · next h =>
          have hh := Option.some.inj hv
          subst q
          exact h
        · contradiction

/-- Both polarities of the transition-table predicate now have
fully specified finite-graph verifier semantics. The positive side
counts reachability layers in the emitted configuration graph. -/
theorem condition_iff_counting {n m : ℕ} (d : Fin n → Fin m → Fin n)
    (L : List (Fin m)) (hL : ∀ a, a ∈ L) (hn : 0 < n)
    (K : MinimalIdeal (Generated d))
    (states : List (Option (Vertex (Fin n) (Fin m) (n^2-1))))
    (hN : states.Nodup) (hS : ∀ p, p ∈ states) :
    FibreCondition K (Generated.typing d) ↔
      ∃ c, Counts (follow d L) (some start) (followArc d L) states
          (Fintype.card (Option (Vertex (Fin n) (Fin m) (n^2-1)))-1) c ∧
        Survey (follow d L) (some start)
          (Fintype.card (Option (Vertex (Fin n) (Fin m) (n^2-1)))-1)
          (fun p => decide (p=some accept)) states c false := by
  classical
  have he := (follows_iff d L hL start accept).trans
    ((accepts_iff_stream d (n^2-1)).trans (verifies_failure d K hn))
  have hp := nonreach_iff_counting (follow d L) (some start) (some accept)
    (followArc d L) (followArc_iff d L) states hN hS
  exact (not_not.symm.trans (not_congr he.symm)).trans hp

end P11.FixedTyping.LabelledGraph.Stream.Config
