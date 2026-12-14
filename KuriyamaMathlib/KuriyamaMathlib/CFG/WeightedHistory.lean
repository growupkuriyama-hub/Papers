import KuriyamaMathlib.CFG.WeightedDerivation

/-! Weighted ancestor history: retain a label only when descending
past a strictly positive number of marks. Zero-mark unary chains
are traversed using the strictly decreasing derivation cost. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def WeightedHistory (R : MixedRules N α) (weight : α → Nat)
    (root A : N) (p q : Word α) (c : Nat) (visited : Finset N) : Prop :=
  ∀ B ∈ visited, ∃ (p₀ q₀ l r : Word α) (c₀ d : Nat),
    CostContext R root B p₀ q₀ c₀ ∧ CostContext R B A l r d ∧
    0 < wordWeight weight l + wordWeight weight r ∧
    p = p₀ ++ l ∧ q = r ++ q₀ ∧ c = c₀ + d

theorem weightedHistory_empty (R : MixedRules N α) (weight : α → Nat) (A : N) :
    WeightedHistory R weight A A [] [] 0 (∅ : Finset N) := by
  intro B hB
  simp at hB

theorem weightedHistory_step (R : MixedRules N α) (weight : α → Nat)
    (root A C : N) (p q l r : Word α) (c n m : Nat)
    (pre post : List (MixedSymbol N α)) (visited : Finset N)
    (hist : WeightedHistory R weight root A p q c visited)
    (hr : R A (pre ++ Sum.inl C :: post))
    (dl : CostDerives R pre l n) (dr : CostDerives R post r m) :
    WeightedHistory R weight root C (p++l) (r++q) (c+n+m+1) visited := by
  intro B hB
  obtain ⟨p₀,q₀,l₀,r₀,c₀,d,ho,hi,hd,hp,hq,hc⟩ := hist B hB
  refine ⟨p₀,q₀,l₀++l,r++r₀,c₀,d+n+m+1,ho,CostContext.child hi hr dl dr,?_,?_,?_,by omega⟩
  · simp only [wordWeight_append]
    omega
  · rw [hp,List.append_assoc]
  · rw [hq,List.append_assoc]

theorem weightedHistory_branch [DecidableEq N]
    (R : MixedRules N α) (weight : α → Nat)
    (root A C : N) (p q l r : Word α) (c n m : Nat)
    (pre post : List (MixedSymbol N α)) (visited : Finset N)
    (outer : CostContext R root A p q c)
    (hist : WeightedHistory R weight root A p q c visited)
    (hr : R A (pre ++ Sum.inl C :: post))
    (dl : CostDerives R pre l n) (dr : CostDerives R post r m)
    (hpos : 0 < wordWeight weight l + wordWeight weight r) :
    WeightedHistory R weight root C (p++l) (r++q) (c+n+m+1) (insert A visited) := by
  intro B hB
  rcases Finset.mem_insert.mp hB with he | hb
  · subst B
    exact ⟨p,q,l,r,c,0+n+m+1,outer,
      by simpa using CostContext.child (CostContext.root (R := R) (A := A)) hr dl dr,
      hpos,rfl,rfl,by omega⟩
  · exact weightedHistory_step R weight root A C p q l r c n m pre post visited hist hr dl dr B hb

/-- The pump is witnessed by actual derivation contexts and its
repeated part contains a positive number of marks. The upper bound
is on the complete region between the outer repeated label's ends. -/
def WeightedPump (R : MixedRules N α) (I : Set N) (weight : α → Nat)
    (w : Word α) (bound : Nat) : Prop :=
  ∃ (A : N) (p q l r y : Word α),
    ReachingContext R I A p q ∧ LocalContext R A A l r ∧
    y ∈ LeastClosedLanguage R A ∧ w=p++(l++y++r)++q ∧
    0 < wordWeight weight l + wordWeight weight r ∧
    wordWeight weight (l++y++r) ≤ bound

theorem weighted_repeat (R : MixedRules N α) (I : Set N) (weight : α → Nat)
    (root A : N) (hroot : root ∈ I) (p q x : Word α) (c k : Nat)
    (visited : Finset N) (hist : WeightedHistory R weight root A p q c visited)
    (bottom : NodeCost R A x k) (hA : A ∈ visited) :
    WeightedPump R I weight (p++x++q) (wordWeight weight (p++x++q)) := by
  obtain ⟨p₀,q₀,l,r,c₀,d,ho,hi,hd,hp,hq,hc⟩ := hist A hA
  have he : p++x++q=p₀++(l++x++r)++q₀ := by
    rw [hp,hq]
    simp only [List.append_assoc]
  refine ⟨A,p₀,q₀,l,r,x,
    by simpa using costContext_reach R I ho (ReachingContext.root root hroot),
    costContext_local R hi,nodeCost_mem R bottom,he,hd,?_⟩
  rw [he]
  simp only [wordWeight_append]
  omega

end KuriyamaMathlib
