import P13.ThreeBlockDFA

/-! Word witnesses for the synchronous-square test (Paper 13, Corollary 2.10).
This file covers the graph equivalences, not the cost of graph traversal. -/

namespace P13.RegularTestGraph

variable {Q A : Type} (step : Q → A → Q)

abbrev run (next : Q → A → Q) (p : Q) (w : List A) : Q := P13.ThreeBlockDFA.run next p w

@[simp] theorem run_nil (p : Q) : run step p [] = p := rfl

@[simp] theorem run_cons (p : Q) (a : A) (w : List A) :
    run step p (a :: w) = run step (step p a) w := rfl

@[simp] theorem run_append (p : Q) (u v : List A) :
    run step p (u ++ v) = run step (run step p u) v := by
  exact P13.ThreeBlockDFA.run_append step p u v

def reaches (p q : Q) : Prop := ∃ w, run step p w = q

theorem reaches_refl (p : Q) : reaches step p p := ⟨[], rfl⟩

theorem reaches_trans {p q r : Q} (h : reaches step p q)
    (k : reaches step q r) : reaches step p r := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  exact ⟨u ++ v, by simp [hu, hv]⟩

def sameSCC (p q : Q) : Prop := reaches step p q ∧ reaches step q p

def pairStep (x : Q × Q) (a : A) : Q × Q := (step x.1 a, step x.2 a)

@[simp] theorem pair_run (p q : Q) (w : List A) :
    run (pairStep step) (p,q) w = (run step p w, run step q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons a w ih => exact ih (step p a) (step q a)

/-- A word follows only edges preserving the SCC of the second coordinate. -/
def stays (q : Q) : List A → Prop
  | [] => True
  | a :: w => sameSCC step q (step q a) ∧ stays (step q a) w

theorem stays_endpoint {q : Q} {w : List A} (h : stays step q w) :
    sameSCC step q (run step q w) := by
  induction w generalizing q with
  | nil => exact ⟨reaches_refl step q, reaches_refl step q⟩
  | cons a w ih =>
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨f, b⟩ := ih h₂
    exact ⟨reaches_trans step h₁.1 f, reaches_trans step b h₁.2⟩

theorem stays_of_return {q : Q} {w : List A}
    (h : reaches step (run step q w) q) : stays step q w := by
  induction w generalizing q with
  | nil => trivial
  | cons a w ih =>
    have h₁ : reaches step q (step q a) := ⟨[a], rfl⟩
    have h₂ : reaches step (step q a) (run step (step q a) w) := ⟨w, rfl⟩
    exact ⟨⟨h₁, reaches_trans step h₂ h⟩, ih (reaches_trans step h h₁)⟩

/-- Clause (ii), on the off-diagonal pairs relevant to clause (i).
The backward search need only reach any diagonal vertex. -/
theorem reset_iff_restricted_diagonal {p q : Q} (hne : p ≠ q) :
    (∃ z : List A, z ≠ [] ∧ run step p z = q ∧ run step q z = q) ↔
    (∃ w : List A, stays step q w ∧ run step p w = run step q w) := by
  constructor
  · rintro ⟨z, _, hp, hq⟩
    exact ⟨z, stays_of_return step ⟨[], by simp [hq]⟩, hp.trans hq.symm⟩
  · rintro ⟨w, hw, heq⟩
    obtain ⟨v, hv⟩ := (stays_endpoint step hw).2
    refine ⟨w ++ v, ?_, ?_, ?_⟩
    · intro h
      have hw0 : w = [] := (List.append_eq_nil_iff.mp h).1
      exact hne (by simpa [hw0] using heq)
    · simpa [heq] using hv
    · simpa using hv

/-- The outgoing edges are distinguished by their labels, not their targets. -/
def hasInternalBranch (r : Q) : Prop :=
  ∃ x a b, a ≠ b ∧ reaches step r x ∧
    reaches step (step x a) r ∧ reaches step (step x b) r

private theorem branch_of_distinct_returns {r x : Q} {u v : List A}
    (hr : reaches step r x) (hu : run step x u = r) (hv : run step x v = r)
    (hlen : u.length = v.length) (hne : u ≠ v) : hasInternalBranch step r := by
  induction u generalizing x v with
  | nil =>
    cases v with
    | nil => exact False.elim (hne rfl)
    | cons b v => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      classical
      by_cases hab : a = b
      · subst b
        exact ih (reaches_trans step hr ⟨[a], rfl⟩) hu hv
          (Nat.succ.inj hlen) (fun h => hne (congrArg (List.cons a) h))
      · exact ⟨x, a, b, hab, hr, ⟨u, hu⟩, ⟨v, hv⟩⟩

/-- Clause (iii) is a single SCC-local branching test. -/
theorem equal_length_returns_iff_internal_branch (r : Q) :
    (∃ u v : List A, u ≠ [] ∧ u ≠ v ∧ u.length = v.length ∧
        run step r u = r ∧ run step r v = r) ↔ hasInternalBranch step r := by
  constructor
  · rintro ⟨u, v, _, hne, hl, hu, hv⟩
    exact branch_of_distinct_returns step (reaches_refl step r) hu hv hl hne
  · rintro ⟨x, a, b, hab, ⟨s, hs⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    let l : List A := s ++ a :: u
    let m : List A := s ++ b :: v
    have hl : run step r l = r := by simp [l, hs, hu]
    have hm : run step r m = r := by simp [m, hs, hv]
    refine ⟨l ++ m, m ++ l, ?_, ?_, ?_, by simp [hl, hm], by simp [hl, hm]⟩
    · simp [l]
    · intro h
      have hc : a :: (u ++ m) = b :: (v ++ l) := by
        simpa [l, m, List.append_assoc] using h
      exact hab (List.cons.inj hc).1
    · simp [Nat.add_comm]

/-- The ordered accepting/rejecting sink set for the separation check. -/
def separates (accept : Q → Bool) (p q : Q) : Prop :=
  ∃ w, accept (run step p w) = true ∧ accept (run step q w) = false

theorem separates_iff_square_targets (accept : Q → Bool) (p q : Q) :
    separates step accept p q ↔
    ∃ s : Q × Q, reaches (pairStep step) (p,q) s ∧
      accept s.1 = true ∧ accept s.2 = false := by
  constructor
  · rintro ⟨w, hp, hq⟩
    exact ⟨(run step p w, run step q w), ⟨w, pair_run step p q w⟩, hp, hq⟩
  · rintro ⟨s, ⟨w, hw⟩, hp, hq⟩
    rw [pair_run] at hw
    subst s
    exact ⟨w, hp, hq⟩

/-- Existence of the four graph marks is exactly existence of the DFA
witnesses consumed by the three-block construction. -/
theorem graph_marks_iff_dfa_witness (accept : Q → Bool) (i : Q) :
    (∃ p q, reaches step i p ∧
      (∃ s : Q × Q, reaches (pairStep step) (p,q) s ∧
        accept s.1 = true ∧ accept s.2 = false) ∧
      (∃ w, stays step q w ∧ run step p w = run step q w) ∧
      hasInternalBranch (pairStep step) (p,q)) ↔
    (∃ p q pre post u v z, run step i pre = p ∧
      accept (run step p post) = true ∧ accept (run step q post) = false ∧
      u ≠ [] ∧ u ≠ v ∧ u.length = v.length ∧
      run step p u = p ∧ run step q u = q ∧ run step p v = p ∧ run step q v = q ∧
      z ≠ [] ∧ run step p z = q ∧ run step q z = q) := by
  have distinct {p q : Q} (h : separates step accept p q) : p ≠ q := by
    rintro rfl
    obtain ⟨w, hp, hq⟩ := h
    rw [hp] at hq
    contradiction
  constructor
  · rintro ⟨p, q, ⟨pre, hpre⟩, htargets, hdiag, hb⟩
    have hs := (separates_iff_square_targets step accept p q).2 htargets
    obtain ⟨z, hz, hzp, hzq⟩ := (reset_iff_restricted_diagonal step (distinct hs)).2 hdiag
    obtain ⟨post, hp, hq⟩ := hs
    obtain ⟨u, v, hu, hne, hl, h₁, h₂⟩ :=
      (equal_length_returns_iff_internal_branch (pairStep step) (p,q)).2 hb
    rw [pair_run, Prod.mk.injEq] at h₁ h₂
    exact ⟨p, q, pre, post, u, v, z, hpre, hp, hq, hu, hne, hl,
      h₁.1, h₁.2, h₂.1, h₂.2, hz, hzp, hzq⟩
  · rintro ⟨p, q, pre, post, u, v, z, hpre, hp, hq, hu, hne, hl, hup, huq, hvp, hvq,
      hz, hzp, hzq⟩
    have hs : separates step accept p q := ⟨post, hp, hq⟩
    refine ⟨p, q, ⟨pre, hpre⟩, (separates_iff_square_targets step accept p q).1 hs,
      (reset_iff_restricted_diagonal step (distinct hs)).1 ⟨z, hz, hzp, hzq⟩, ?_⟩
    apply (equal_length_returns_iff_internal_branch (pairStep step) (p,q)).1
    exact ⟨u, v, hu, hne, hl, by simp [hup, huq], by simp [hvp, hvq]⟩

end P13.RegularTestGraph
