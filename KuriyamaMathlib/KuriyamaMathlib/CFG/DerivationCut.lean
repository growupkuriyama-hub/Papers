import KuriyamaMathlib.CFG.CostContext

/-! Locate any terminal position in a successful mixed RHS derivation.
The decomposition preserves the exact sentential form, yield, and cost.
Empty-yield siblings are handled by the strict upper inequality. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def LocatedSymbol (R : MixedRules N α) (rhs : List (MixedSymbol N α))
    (w : Word α) (n j : Nat) : Prop :=
  ∃ (pre : List (MixedSymbol N α)) (s : MixedSymbol N α)
    (post : List (MixedSymbol N α)) (l x r : Word α) (a b c : Nat),
    rhs = pre ++ s :: post ∧ w = l ++ x ++ r ∧ n = a + b + c ∧
    l.length ≤ j ∧ j < l.length + x.length ∧
    CostDerives R pre l a ∧ CostDerives R [s] x b ∧ CostDerives R post r c

theorem costDerives_locate (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) (j : Nat) (hj : j < w.length) :
    LocatedSymbol R rhs w n j := by
  induction d generalizing j with
  | nil => simp at hj
  | @terminal a rhs w n dt ih =>
    by_cases h : j = 0
    · refine ⟨[], Sum.inr a, rhs, [], [a], w, 0, 0, n,
        rfl, rfl, by omega, by simp, ?_, CostDerives.nil,
        CostDerives.terminal a CostDerives.nil, dt⟩
      simp [h]
    · have hj' : j - 1 < w.length := by simp at hj; omega
      obtain ⟨pre, s, post, l, x, r, a₀, b, c, he, hw, hn,
        hle, hlt, dl, dx, dr⟩ := ih (j - 1) hj'
      refine ⟨Sum.inr a :: pre, s, post, a :: l, x, r, a₀, b, c,
        ?_, ?_, hn, ?_, ?_, CostDerives.terminal a dl, dx, dr⟩
      · simp only [List.cons_append, he]
      · simpa only [List.cons_append] using congrArg (List.cons a) hw
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    by_cases h : j < x.length
    · refine ⟨[], Sum.inl A, rest, [], x, y, 0, n + 1, m,
        rfl, rfl, by omega, by simp, by simpa using h,
        CostDerives.nil, costDerives_singleton R A hr dh, dt⟩
    · have hj' : j - x.length < y.length := by
        simp only [List.length_append] at hj
        omega
      obtain ⟨pre, s, post, l, z, r, a, b, c, he, hw, hn,
        hle, hlt, dl, dz, dr⟩ := ihTail (j - x.length) hj'
      refine ⟨Sum.inl A :: pre, s, post, x ++ l, z, r, n + a + 1, b, c,
        ?_, ?_, by omega, ?_, ?_, CostDerives.nonterminal A hr dh dl, dz, dr⟩
      · simp only [List.cons_append, he]
      · simpa only [List.append_assoc] using congrArg (fun t => x ++ t) hw
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega

/-- Invert a derivation of one symbol. These are the only two
possibilities at the position located by costDerives_locate. -/
theorem costDerives_one_terminal (R : MixedRules N α) (a : α)
    (x : Word α) (n : Nat) (d : CostDerives R [Sum.inr a] x n) :
    x = [a] ∧ n = 0 := by
  cases d with
  | terminal _ dt =>
    cases dt
    exact ⟨rfl, rfl⟩

theorem costDerives_one_nonterminal (R : MixedRules N α) (A : N)
    (x : Word α) (n : Nat) (d : CostDerives R [Sum.inl A] x n) :
    ∃ k, NodeCost R A x k ∧ n = k + 1 := by
  cases d with
  | nonterminal _ hr dh dt =>
    cases dt
    exact ⟨_, ⟨_, hr, by simpa using dh⟩, by omega⟩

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

end KuriyamaMathlib
