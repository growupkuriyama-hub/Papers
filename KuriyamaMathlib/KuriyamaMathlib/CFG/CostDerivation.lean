import KuriyamaMathlib.CFG.ReachingContext

/-! Cost-indexed successful derivations of mixed sentential forms.
The cost counts exactly nonterminal expansions, not terminal symbols.
This single inductive family enables ordinary induction on derivations.
It is connected to the existing 01 least-closed semantics, rather than
postulating the equivalence. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

inductive CostDerives (R : MixedRules N α) :
    List (MixedSymbol N α) → Word α → Nat → Prop
  | nil : CostDerives R [] [] 0
  | terminal (a : α) {rhs w n} (d : CostDerives R rhs w n) :
      CostDerives R (Sum.inr a :: rhs) (a :: w) n
  | nonterminal (A : N) {body rest x y n m}
      (hr : R A body) (head : CostDerives R body x n)
      (tail : CostDerives R rest y m) :
      CostDerives R (Sum.inl A :: rest) (x ++ y) (n + m + 1)

def CostNodeLanguage (R : MixedRules N α) (A : N) : Set (Word α) :=
  {w | ∃ body n, R A body ∧ CostDerives R body w n}

theorem costDerives_realizes (R : MixedRules N α) (X : N → Set (Word α))
    (hX : GrammarClosed R X) {rhs : List (MixedSymbol N α)}
    {w : Word α} {n : Nat} (d : CostDerives R rhs w n) :
    RhsRealizes X rhs w := by
  induction d with
  | nil => rfl
  | terminal a d ih =>
    exact ⟨_, rfl, ih⟩
  | nonterminal A hr head tail ihHead ihTail =>
    exact ⟨_, _, rfl, hX A ⟨_, hr, ihHead⟩, ihTail⟩

theorem realizes_costDerives (R : MixedRules N α)
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (h : RhsRealizes (CostNodeLanguage R) rhs w) :
    ∃ n, CostDerives R rhs w n := by
  induction rhs generalizing w with
  | nil =>
    have he : w = [] := h
    subst w
    exact ⟨0, CostDerives.nil⟩
  | cons s rhs ih =>
    cases s with
    | inr a =>
      rcases h with ⟨v, rfl, hv⟩
      rcases ih v hv with ⟨n, hn⟩
      exact ⟨n, CostDerives.terminal a hn⟩
    | inl A =>
      rcases h with ⟨x, y, rfl, hx, hy⟩
      rcases hx with ⟨body, n, hr, hd⟩
      rcases ih y hy with ⟨m, ht⟩
      exact ⟨n + m + 1, CostDerives.nonterminal A hr hd ht⟩

theorem costNodeLanguage_closed (R : MixedRules N α) :
    GrammarClosed R (CostNodeLanguage R) := by
  intro A w hw
  rcases hw with ⟨rhs, hr, hd⟩
  rcases realizes_costDerives R rhs w hd with ⟨n, hn⟩
  exact ⟨rhs, n, hr, hn⟩

theorem costNodeLanguage_eq_least (R : MixedRules N α) (A : N) :
    CostNodeLanguage R A = LeastClosedLanguage R A := by
  apply Set.Subset.antisymm
  · rintro w ⟨rhs, n, hr, hd⟩
    intro X hX
    exact hX A ⟨rhs, hr, costDerives_realizes R X hX hd⟩
  · exact leastClosed_subset R (costNodeLanguage_closed R) A

theorem costDerives_append (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {x : Word α} {n : Nat}
    (d : CostDerives R rhs x n)
    {rest : List (MixedSymbol N α)} {y : Word α} {m : Nat}
    (e : CostDerives R rest y m) :
    CostDerives R (rhs ++ rest) (x ++ y) (n + m) := by
  induction d with
  | nil => simpa using e
  | terminal a d ih =>
    exact CostDerives.terminal a ih
  | @nonterminal A body tail u v k l hr head dt ihHead ihTail =>
    have h := CostDerives.nonterminal A hr head ihTail
    have hn : k + (l + m) + 1 = k + l + 1 + m := by omega
    rw [hn] at h
    simpa only [List.cons_append, List.append_assoc] using h

theorem costDerives_singleton (R : MixedRules N α)
    (A : N) {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (hr : R A rhs) (d : CostDerives R rhs w n) :
    CostDerives R [Sum.inl A] w (n + 1) := by
  simpa using CostDerives.nonterminal A hr d (CostDerives.nil (R := R))

/-- A least-cost successful node derivation exists for every generated word. -/
theorem minimum_node_cost (R : MixedRules N α) (A : N) (w : Word α)
    (hw : w ∈ LeastClosedLanguage R A) :
    ∃ n, (∃ rhs, R A rhs ∧ CostDerives R rhs w n) ∧
      ∀ m, (∃ rhs, R A rhs ∧ CostDerives R rhs w m) → n ≤ m := by
  classical
  rw [← costNodeLanguage_eq_least] at hw
  rcases hw with ⟨rhs, n, hr, hd⟩
  let P : Nat → Prop := fun k => ∃ rhs, R A rhs ∧ CostDerives R rhs w k
  have hex : ∃ k, P k := ⟨n, rhs, hr, hd⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩

end KuriyamaMathlib
