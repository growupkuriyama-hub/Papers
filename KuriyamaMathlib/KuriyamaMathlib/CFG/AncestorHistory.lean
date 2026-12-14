import KuriyamaMathlib.CFG.PrefixBlockBound

/-! History of a distinguished path in a minimum-cost derivation.
Every ancestor is witnessed by an actual outer context and a positive-cost
inner context. The history is not merely a list of arbitrary labels. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def AncestorHistory (R : MixedRules N α) (root A : N)
    (p q : Word α) (c : Nat) (visited : Finset N) : Prop :=
  ∀ B ∈ visited, ∃ (p₀ q₀ l r : Word α) (c₀ d : Nat),
    CostContext R root B p₀ q₀ c₀ ∧ CostContext R B A l r d ∧
    0 < d ∧ p = p₀ ++ l ∧ q = r ++ q₀ ∧ c = c₀ + d

theorem ancestorHistory_empty (R : MixedRules N α) (A : N) :
    AncestorHistory R A A [] [] 0 (∅ : Finset N) := by
  intro B hB
  simp at hB

theorem ancestorHistory_child [DecidableEq N] (R : MixedRules N α)
    (root A C : N) (p q l r : Word α) (c n m : Nat)
    (pre post : List (MixedSymbol N α)) (visited : Finset N)
    (outer : CostContext R root A p q c)
    (hist : AncestorHistory R root A p q c visited)
    (hr : R A (pre ++ Sum.inl C :: post))
    (dl : CostDerives R pre l n) (dr : CostDerives R post r m) :
    AncestorHistory R root C (p ++ l) (r ++ q) (c + n + m + 1)
      (insert A visited) := by
  intro B hB
  rcases Finset.mem_insert.mp hB with h | h
  · subst B
    exact ⟨p, q, l, r, c, 0 + n + m + 1, outer,
      by simpa using (CostContext.child (CostContext.root (R := R) (A := A)) hr dl dr),
      by omega, rfl, rfl, by omega⟩
  · obtain ⟨p₀, q₀, l₀, r₀, c₀, d, ho, hi, hd, hp, hq, hc⟩ := hist B h
    refine ⟨p₀, q₀, l₀ ++ l, r ++ r₀, c₀, d + n + m + 1, ho,
      CostContext.child hi hr dl dr, by omega, ?_, ?_, by omega⟩
    · rw [hp, List.append_assoc]
    · rw [hq, List.append_assoc]

theorem current_not_in_history (R : MixedRules N α) (I : Set N)
    (root A : N) (hroot : root ∈ I)
    (p q x : Word α) (c k : Nat) (visited : Finset N)
    (hist : AncestorHistory R root A p q c visited)
    (bottom : NodeCost R A x k)
    (hf : (grammarLanguage R I).Finite)
    (hmin : ∀ j, NodeCost R root (p ++ x ++ q) j → c + k ≤ j) :
    A ∉ visited := by
  intro hA
  obtain ⟨p₀, q₀, l, r, c₀, d, ho, hi, hd, hp, hq, hc⟩ := hist A hA
  apply minimum_cost_excludes_loop R I root A hroot p₀ q₀ l r x c₀ d k ho hi hd bottom hf
  intro j hj
  have he : p ++ x ++ q = p₀ ++ (l ++ x ++ r) ++ q₀ := by
    rw [hp, hq]
    simp only [List.append_assoc]
  have h := hmin j (by simpa only [he] using hj)
  omega

end KuriyamaMathlib
