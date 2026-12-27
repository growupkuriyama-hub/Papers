import P13.GeneralTree
import P13.GeneralMarked

/-! The automaton of Section 4: the language of a partial word of size m is accepted
by a nondeterministic automaton with (m+1)θ states and without epsilon transitions, where
θ is the number of types including the identity. -/
namespace P13.General

open Finset

variable {A T : Type*} [Monoid T] (τ : Typing A T)

/-- State (i,x): the entries before i are read, and x is the type read in entry i. -/
def patStep (Q : List (A ⊕ T)) (p : ℕ × T) (a : A) (q : ℕ × T) : Prop :=
  (Q[p.1]? = some (Sum.inl a) ∧ p.2 = 1 ∧ q = (p.1+1, 1)) ∨
    ∃ t, Q[p.1]? = some (Sum.inr t) ∧
      (q = (p.1, p.2 * τ.ty [a]) ∨ (p.2 * τ.ty [a] = t ∧ q = (p.1+1, 1)))

variable {τ}

theorem slot_path {Q : List (A ⊕ T)} {i : ℕ} {t : T} (hi : Q[i]? = some (Sum.inr t)) :
    ∀ (u : List A) (x : T), u ≠ [] → x * τ.ty u = t → Path (patStep τ Q) (i, x) u (i+1, 1)
  | [], _, h, _ => (h rfl).elim
  | [a], x, _, h => .cons (.inr ⟨t, hi, .inr ⟨h, rfl⟩⟩) (.nil _)
  | a :: b :: u, x, _, h => by
    have e : τ.ty (a :: b :: u) = τ.ty [a] * τ.ty (b :: u) := τ.app [a] (b :: u)
    exact .cons (.inr ⟨t, hi, .inl rfl⟩)
      (slot_path hi (b :: u) _ (List.cons_ne_nil _ _) (by rw [mul_assoc, ← e]; exact h))

theorem path_slot {Q : List (A ⊕ T)} {i m : ℕ} {t : T} (hi : Q[i]? = some (Sum.inr t)) (him : i < m)
    {p : ℕ × T} {w : List A} {q : ℕ × T} (h : Path (patStep τ Q) p w q) : ∀ x, p = (i, x) →
    q = (m, 1) → ∃ u v, w = u ++ v ∧ x * τ.ty u = t ∧ Path (patStep τ Q) (i+1, 1) v (m, 1) := by
  induction h with
  | nil q =>
    intro x h1 h2
    rw [h1] at h2
    have := (Prod.mk.inj h2).1
    omega
  | @cons p p' q a w hs hp ih =>
    intro x h1 h2
    subst h1
    subst h2
    rcases hs with ⟨h3, _⟩ | ⟨t', h3, h4⟩
    · rw [hi] at h3; simp at h3
    · rw [hi] at h3
      obtain rfl : t = t' := by simpa using h3
      rcases h4 with rfl | ⟨h4, rfl⟩
      · obtain ⟨u, v, rfl, h5, h6⟩ := ih _ rfl rfl
        refine ⟨a :: u, v, rfl, ?_, h6⟩
        have e : τ.ty (a :: u) = τ.ty [a] * τ.ty u := τ.app [a] u
        rw [e, ← mul_assoc]; exact h5
      · exact ⟨[a], w, rfl, h4, hp⟩

/-- The slots ask for nonempty words. -/
def NoOnes (Q : List (A ⊕ T)) : Prop := ∀ t, Sum.inr t ∈ Q → t ≠ 1

theorem fits_iff_path : ∀ (Q' pre : List (A ⊕ T)) (w : List A), NoOnes Q' →
    (Fits τ Q' w ↔ Path (patStep τ (pre ++ Q')) (pre.length, 1) w ((pre ++ Q').length, 1))
  | [], pre, w, _ => by
    simp only [List.append_nil]
    constructor
    · intro h
      have h : w = [] := h
      rw [h]; exact .nil _
    · intro h
      cases h with
      | nil => rfl
      | cons hs _ => rcases hs with ⟨h, _⟩ | ⟨t, h, _⟩ <;> simp at h
  | Sum.inl a :: Q', pre, w, hn => by
    have ih := fun v => fits_iff_path Q' (pre ++ [Sum.inl a]) v fun t ht => hn t (by simp [ht])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at ih
    have hi : (pre ++ Sum.inl a :: Q')[pre.length]? = some (Sum.inl a) := by simp
    simp only [List.length_append, List.length_cons]
    constructor
    · rintro ⟨v, rfl, hv⟩
      exact .cons (.inl ⟨hi, rfl, rfl⟩) ((ih v).mp hv)
    · intro h
      generalize hq : (pre.length + (Q'.length + 1), (1 : T)) = q at h
      cases h with
      | nil => have := (Prod.mk.inj hq).1; omega
      | cons hs hp =>
        subst hq
        rcases hs with ⟨h, _, rfl⟩ | ⟨t, h, _⟩
        · simp only [hi, Option.some.injEq, Sum.inl.injEq] at h
          subst h
          exact ⟨_, rfl, (ih _).mpr hp⟩
        · rw [hi] at h; simp at h
  | Sum.inr t :: Q', pre, w, hn => by
    have ih := fun v => fits_iff_path Q' (pre ++ [Sum.inr t]) v fun t ht => hn t (by simp [ht])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at ih
    have hi : (pre ++ Sum.inr t :: Q')[pre.length]? = some (Sum.inr t) := by simp
    simp only [List.length_append, List.length_cons]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      have hne : u ≠ [] := by
        rintro rfl
        exact hn t (by simp) (by rw [← hu, τ.nil])
      exact (slot_path hi u 1 hne (by rw [one_mul]; exact hu)).append ((ih v).mp hv)
    · intro h
      obtain ⟨u, v, rfl, h1, h2⟩ := path_slot hi (by omega) h 1 rfl rfl
      exact ⟨u, v, rfl, by simpa using h1, (ih v).mpr h2⟩

/-- The automaton with finitely many states. -/
def finStep (τ : Typing A T) (Q : List (A ⊕ T)) (p : Fin (Q.length+1) × T) (a : A)
    (q : Fin (Q.length+1) × T) : Prop := patStep τ Q (p.1.val, p.2) a (q.1.val, q.2)

theorem path_fin {Q : List (A ⊕ T)} {p q : ℕ × T} {w : List A} (h : Path (patStep τ Q) p w q)
    (hq : q.1 ≤ Q.length) : p.1 ≤ Q.length ∧ ∀ (hp : p.1 < Q.length+1) (hq : q.1 < Q.length+1),
      Path (finStep τ Q) (⟨p.1, hp⟩, p.2) w (⟨q.1, hq⟩, q.2) := by
  induction h with
  | nil => exact ⟨hq, fun _ _ => .nil _⟩
  | @cons p p' q a w hs _ ih =>
    obtain ⟨h1, h2⟩ := ih hq
    have hle : p.1 ≤ p'.1 := by
      rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩ <;> simp
    refine ⟨hle.trans h1, fun hp hq => ?_⟩
    have hp' : p'.1 < Q.length+1 := Nat.lt_succ_of_le h1
    have hs' : finStep τ Q (⟨p.1, hp⟩, p.2) a (⟨p'.1, hp'⟩, p'.2) := hs
    exact .cons hs' (h2 hp' hq)

theorem fin_path {Q : List (A ⊕ T)} {p q : Fin (Q.length+1) × T} {w : List A}
    (h : Path (finStep τ Q) p w q) : Path (patStep τ Q) (p.1.val, p.2) w (q.1.val, q.2) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

/-- The automaton accepts the words that fit. -/
theorem fits_iff_accepts {Q : List (A ⊕ T)} (hn : NoOnes Q) (w : List A) : Fits τ Q w ↔
    Path (finStep τ Q) (⟨0, by omega⟩, 1) w (⟨Q.length, by omega⟩, 1) := by
  have h := fits_iff_path (τ := τ) Q [] w hn
  simp only [List.nil_append, List.length_nil] at h
  rw [h]
  exact ⟨fun h => (path_fin h le_rfl).2 _ _, fun h => fin_path h⟩

end P13.General
