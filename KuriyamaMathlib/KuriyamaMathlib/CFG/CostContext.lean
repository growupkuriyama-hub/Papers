import KuriyamaMathlib.CFG.FiniteLanguagePumping

/-! Cost-indexed one-hole contexts. The cost is the number of expansions
outside the distinguished node, including expansions on its ancestor path.
Plugging a node body adds exactly that cost to its body cost. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def NodeCost (R : MixedRules N α) (A : N) (w : Word α) (n : Nat) : Prop :=
  ∃ rhs, R A rhs ∧ CostDerives R rhs w n

theorem nodeCost_mem (R : MixedRules N α) {A : N} {w : Word α} {n : Nat}
    (h : NodeCost R A w n) : w ∈ LeastClosedLanguage R A := by
  rw [← costNodeLanguage_eq_least]
  rcases h with ⟨rhs, hr, hd⟩
  exact ⟨rhs, n, hr, hd⟩

inductive CostContext (R : MixedRules N α) (A : N) :
    N → Word α → Word α → Nat → Prop
  | root : CostContext R A A [] [] 0
  | child {B C : N} {p q l r : Word α} {c n m : Nat}
      {pre post : List (MixedSymbol N α)}
      (h : CostContext R A B p q c)
      (hr : R B (pre ++ Sum.inl C :: post))
      (dl : CostDerives R pre l n)
      (dr : CostDerives R post r m) :
      CostContext R A C (p ++ l) (r ++ q) (c + n + m + 1)

theorem costContext_reach (R : MixedRules N α) (I : Set N)
    {A B : N} {p q l r : Word α} {c : Nat}
    (h : CostContext R A B l r c)
    (hA : ReachingContext R I A p q) :
    ReachingContext R I B (p ++ l) (r ++ q) := by
  induction h with
  | root => simpa using hA
  | @child B C l₀ r₀ l₁ r₁ c n m pre post h hr dl dr ih =>
    have h1 := ReachingContext.child B C (p ++ l₀) (r₀ ++ q) l₁ r₁ pre post ih hr
      (costDerives_realizes R _ (leastClosed_closed R) dl)
      (costDerives_realizes R _ (leastClosed_closed R) dr)
    simpa only [List.append_assoc] using h1

theorem costContext_local (R : MixedRules N α) {A B : N}
    {p q : Word α} {c : Nat} (h : CostContext R A B p q c) :
    LocalContext R A B p q := by
  have hA : ReachingContext R ({A} : Set N) A [] [] :=
    ReachingContext.root A (by simp)
  simpa [LocalContext] using costContext_reach R {A} h hA

theorem costContext_plug (R : MixedRules N α) {A B : N}
    {p q : Word α} {c : Nat} (h : CostContext R A B p q c)
    {x : Word α} {k : Nat} (hx : NodeCost R B x k) :
    NodeCost R A (p ++ x ++ q) (c + k) := by
  induction h generalizing x k with
  | root => simpa using hx
  | @child B C p q l r c n m pre post h hr dl dr ih =>
    rcases hx with ⟨body, hb, hd⟩
    have hs := costDerives_singleton R C hb hd
    have ht := costDerives_append R (costDerives_append R dl hs) dr
    have hBody : CostDerives R (pre ++ Sum.inl C :: post)
        (l ++ x ++ r) (n + m + 1 + k) := by
      have he : n + (k + 1) + m = n + m + 1 + k := by omega
      rw [he] at ht
      simpa only [List.append_assoc, List.singleton_append] using ht
    have hNode : NodeCost R B (l ++ x ++ r) (n + m + 1 + k) :=
      ⟨_, hr, hBody⟩
    have hOut := ih hNode
    have he : c + (n + m + 1 + k) = c + n + m + 1 + k := by omega
    rw [he] at hOut
    simpa only [List.append_assoc] using hOut

/-- A positive-cost repeated label on a genuine decomposition of a
minimum-cost derivation is impossible for a finite language.
The outer and inner contexts are extracted from the chosen derivation
in the subsequent path decomposition layer; no arbitrary loop is ruled out. -/
theorem minimum_cost_excludes_loop (R : MixedRules N α) (I : Set N)
    (A B : N) (hA : A ∈ I)
    (p q l r y : Word α) (c d k : Nat)
    (outer : CostContext R A B p q c)
    (loop : CostContext R B B l r d) (hd : 0 < d)
    (bottom : NodeCost R B y k)
    (hf : (grammarLanguage R I).Finite)
    (hmin : ∀ j, NodeCost R A (p ++ (l ++ y ++ r) ++ q) j → c + d + k ≤ j) :
    False := by
  have hr := costContext_reach R I outer (ReachingContext.root A hA)
  have hr' : ReachingContext R I B p q := by simpa using hr
  obtain ⟨hl, hq⟩ := finite_reachable_loop_empty R I B p q l r y hr'
    (costContext_local R loop) (nodeCost_mem R bottom) hf
  have hs := costContext_plug R outer bottom
  have hs' : NodeCost R A (p ++ (l ++ y ++ r) ++ q) (c + k) := by
    simpa [hl, hq] using hs
  have hle := hmin (c + k) hs'
  omega

end KuriyamaMathlib
