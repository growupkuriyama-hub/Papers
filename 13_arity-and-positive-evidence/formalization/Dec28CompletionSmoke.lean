import P13.GeneralTheorem29

/-! Section 4 and Section 5.2 of the edition of 28 December 2026 for arbitrary
MCFGs with at least two holes. -/
open P13.General

-- Lemma 4.2, Lemma 5.3, Lemma 5.4, the subtree bound, and Theorem 2.9
#check @height_bound
#check @dense
#check @records_determine
#check @subtree_bound
#check @short_completions

-- a slot is filled by a nonempty word of its type, and slots may be adjacent
example {A S : Type*} [Semigroup S] (s : P11.FixedTyping.PosWord A →ₙ* S) (t u : S) (w : List A) :
    PFits s [Sum.inr t, Sum.inr u] w ↔ ∃ x y : P11.FixedTyping.PosWord A,
      w = x.val.toList ++ y.val.toList ∧ s x = t ∧ s y = u := by
  constructor
  · rintro ⟨x, v, rfl, hx, y, v', rfl, hy, rfl⟩
    exact ⟨x, y, by simp, hx, hy⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact ⟨x, _, rfl, hx, y, [], by simp, hy, rfl⟩

#print axioms height_bound
#print axioms dense
#print axioms records_determine
#print axioms subtree_bound
#print axioms short_completions
