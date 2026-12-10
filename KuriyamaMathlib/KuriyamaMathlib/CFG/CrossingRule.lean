import KuriyamaMathlib.CFG.DerivationCut

/-! A lowest rule straddling a designated interval of length at least two.
The proof descends only when the entire interval fits in one nonterminal
yield. This works with nullable siblings and unary rules, with termination
justified by derivation cost, not by the length of the yield. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def CrossingRule (R : MixedRules N α) (I : Set N)
    (P V Q : Word α) : Prop :=
  ∃ (A : N) (p q l r v₁ v₂ : Word α)
      (pre post : List (MixedSymbol N α)),
    ReachingContext R I A p q ∧ R A (pre++post) ∧
    RhsRealizes (LeastClosedLanguage R) pre (l++v₁) ∧
    RhsRealizes (LeastClosedLanguage R) post (v₂++r) ∧
    P = p++l ∧ Q = r++q ∧ V = v₁++v₂ ∧
    v₁ ≠ [] ∧ v₂ ≠ [] ∧ pre ≠ []

theorem crossingRule_of_cost (R : MixedRules N α) (I : Set N)
    (P V Q : Word α) (hV : 2 ≤ V.length) :
    ∀ (fuel : Nat) (A : N) (p q l r : Word α) (k : Nat),
      k < fuel → ReachingContext R I A p q →
      P = p++l → Q = r++q → NodeCost R A (l++V++r) k →
      CrossingRule R I P V Q := by
  intro fuel
  induction fuel with
  | zero => intro A p q l r k hk; omega
  | succ fuel ih =>
    intro A p q l r k hk hreach hP hQ hd
    obtain ⟨rhs,hrule,dd⟩ := hd
    have hj : l.length < (l++V++r).length := by
      simp only [List.length_append]
      omega
    obtain ⟨pre,s,post,l₀,x,r₀,nL,nX,nR,hrhs,hw,hcost,hle,hlt,dl,dx,dr⟩ :=
      costDerives_locate R dd l.length hj
    have hw' : l ++ (V ++ r) = l₀ ++ x ++ r₀ := by
      simpa only [List.append_assoc] using hw
    obtain ⟨a,b,ha,hx,hVr,hb⟩ := cut_append_middle hw' hle hlt
    have hrule' : R A (pre++s::post) := hrhs ▸ hrule
    by_cases hfit : V.length ≤ b.length
    · obtain ⟨t,ht,hr⟩ := append_prefix_compare hVr.symm hfit
      cases s with
      | inr letter =>
        obtain ⟨he,_⟩ := costDerives_one_terminal R letter x nX dx
        have hn := congrArg List.length (hx.symm.trans he)
        simp only [List.length_append,List.length_singleton] at hn
        omega
      | inl B =>
        obtain ⟨k',hChild,hk'⟩ := costDerives_one_nonterminal R B x nX dx
        have hd' : NodeCost R B (a++V++t) k' := by
          simpa only [hx,ht,List.append_assoc] using hChild
        have hreach' := ReachingContext.child A B p q l₀ r₀ pre post
          hreach hrule'
          (costDerives_realizes R _ (leastClosed_closed R) dl)
          (costDerives_realizes R _ (leastClosed_closed R) dr)
        apply ih B (p++l₀) (r₀++q) a t k' (by omega) hreach'
        · simpa only [ha,List.append_assoc] using hP
        · simpa only [hr,List.append_assoc] using hQ
        · exact hd'
    · have hle' : b.length ≤ V.length := by omega
      obtain ⟨t,ht,hr⟩ := append_prefix_compare hVr hle'
      have htne : t ≠ [] := by
        intro he
        rw [ht,he,List.append_nil] at hfit
        exact hfit (Nat.le_refl _)
      refine ⟨A,p,q,l,r,b,t,pre++[s],post,hreach,?_,?_,?_,
        hP,hQ,ht,hb,htne,by simp⟩
      · simpa only [List.append_assoc,List.singleton_append] using hrule'
      · have h := costDerives_realizes R _ (leastClosed_closed R)
          (costDerives_append R dl dx)
        simpa only [ha,hx,List.append_assoc] using h
      · simpa only [hr] using costDerives_realizes R _ (leastClosed_closed R) dr

theorem crossingRule_exists (R : MixedRules N α) (I : Set N)
    (P V Q : Word α) (hV : 2 ≤ V.length)
    (hw : P++V++Q ∈ grammarLanguage R I) : CrossingRule R I P V Q := by
  obtain ⟨A,hA,h⟩ := hw
  obtain ⟨k,hd,_⟩ := minimum_node_cost R A (P++V++Q) h
  exact crossingRule_of_cost R I P V Q hV (k+1) A [] [] P Q k (by omega)
    (ReachingContext.root A hA) (by simp) (by simp) hd

end KuriyamaMathlib
