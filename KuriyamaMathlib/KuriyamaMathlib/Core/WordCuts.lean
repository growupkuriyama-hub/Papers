import KuriyamaMathlib.Core.Observation

/-! Word-cut lemmas, independent of grammars and derivation costs. -/
namespace KuriyamaMathlib
universe u
variable {α : Type u}

/-- Comparing two decompositions of a list at ordered cut positions. -/
theorem append_prefix_compare {a b l r : Word α}
    (h : a ++ b = l ++ r) (hle : l.length ≤ a.length) :
    ∃ u : Word α, a = l ++ u ∧ r = u ++ b := by
  induction l generalizing a with
  | nil =>
    exact ⟨a, rfl, by simpa using h.symm⟩
  | cons z l ih =>
    cases a with
    | nil => simp at hle
    | cons t a =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨he, h⟩
      subst t
      obtain ⟨u, hu, hv⟩ := ih h (by simpa using hle)
      exact ⟨u, by simp only [hu, List.cons_append], hv⟩

/-- The first position after a cut lies in one nonempty right-hand piece. -/
theorem cut_append_middle {a b l x r : Word α}
    (h : a ++ b = l ++ x ++ r)
    (hle : l.length ≤ a.length) (hlt : a.length < l.length + x.length) :
    ∃ u v : Word α, a = l ++ u ∧ x = u ++ v ∧ b = v ++ r ∧ v ≠ [] := by
  have h₁ : a ++ b = l ++ (x ++ r) := by simpa only [List.append_assoc] using h
  obtain ⟨u, hu, hv⟩ := append_prefix_compare h₁ hle
  have hl : u.length < x.length := by
    rw [hu, List.length_append] at hlt
    omega
  obtain ⟨v, hx, hb⟩ := append_prefix_compare hv hl.le
  refine ⟨u, v, hu, hx, hb, ?_⟩
  intro he
  rw [hx, he, List.append_nil] at hl
  omega


/-- Dual of append_prefix_compare, obtained by reversing words. -/
theorem append_suffix_compare {a b l r : Word α}
    (h : a ++ b = l ++ r) (hle : b.length ≤ r.length) :
    ∃ u : Word α, r = u ++ b ∧ a = l ++ u := by
  have he : r.reverse ++ l.reverse = b.reverse ++ a.reverse := by
    simpa only [List.reverse_append] using congrArg List.reverse h.symm
  obtain ⟨u, hu, hv⟩ := append_prefix_compare he (by simpa using hle)
  refine ⟨u.reverse, ?_, ?_⟩
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hu
  · simpa only [List.reverse_append, List.reverse_reverse] using congrArg List.reverse hv

theorem last_letter_eq {p q : Word α} {a b : α}
    (h : p ++ [a] = q ++ [b]) : a = b := by
  have he : a :: p.reverse = b :: q.reverse := by
    simpa using congrArg List.reverse h
  exact (List.cons.inj he).1

end KuriyamaMathlib
