import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.CFG.DerivationCut

/-! Generic minimum-word bounds used by prop:culminative.
No nonterminal reachability or reduced-grammar assumption is needed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem costDerives_long_child (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {w : Word α} {k : Nat}
    (d : CostDerives R rhs w k) (h : rhs.length < w.length) :
    ∃ (B : N) (pre post : List (MixedSymbol N α)) (l x r : Word α)
      (a b c : Nat), rhs=pre++Sum.inl B::post ∧ w=l++x++r ∧
        x≠[] ∧ NodeCost R B x b ∧ CostDerives R pre l a ∧
        CostDerives R post r c ∧ b<k := by
  induction d with
  | nil => simp at h
  | @terminal a rhs w k dt ih =>
    have hh : rhs.length<w.length := by simpa using h
    obtain ⟨B,pre,post,l,x,r,a',b,c,he,hw,hx,hb,dl,dr,hk⟩ := ih hh
    exact ⟨B,Sum.inr a::pre,post,a::l,x,r,a',b,c,
      by simp [he],by simp [hw],hx,hb,CostDerives.terminal a dl,dr,hk⟩
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    by_cases hx : x=[]
    · have hh : rest.length<y.length := by simp [hx] at h; omega
      obtain ⟨B,pre,post,l,z,r,a,b,c,he,hw,hz,hb,dl,dr,hk⟩ := ihTail hh
      refine ⟨B,Sum.inl A::pre,post,x++l,z,r,n+a+1,b,c,?_,?_,hz,hb,
        CostDerives.nonterminal A hr dh dl,dr,by omega⟩
      · simp [he]
      · simp [hw,List.append_assoc]
    · exact ⟨A,[],rest,[],x,y,0,n,m,rfl,by simp,hx,⟨body,hr,dh⟩,
        CostDerives.nil,dt,by omega⟩

theorem reachable_short_nonempty_node (R : MixedRules N α) (I : Set N)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ) :
    ∀ k (A : N) (p q w : Word α),
      ReachingContext R I A p q → NodeCost R A w k → w≠[] →
      ∃ (B : N) (p' q' y : Word α), ReachingContext R I B p' q' ∧
        y∈LeastClosedLanguage R B ∧ y≠[] ∧ y.length≤ρ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A p q w hreach hd hw
    by_cases hlen : w.length≤ρ
    · exact ⟨A,p,q,w,hreach,nodeCost_mem R hd,hw,hlen⟩
    · obtain ⟨rhs,hr,dd⟩ := hd
      obtain ⟨B,pre,post,l,x,r,a,b,c,he,_,hx,hb,dl,dr,hk⟩ :=
        costDerives_long_child R dd (by have hh := hρ A rhs hr; omega)
      have hreach' := ReachingContext.child A B p q l r pre post hreach
        (he ▸ hr) (costDerives_realizes R _ (leastClosed_closed R) dl)
        (costDerives_realizes R _ (leastClosed_closed R) dr)
      exact ih b hk B (p++l) (r++q) x hreach' hb hx

theorem finite_language_kernel_minimum [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (hf : (grammarLanguage R I).Finite) (hne : (grammarLanguage R I).Nonempty)
    (m κ : Nat) (hmin : ∀ w∈grammarLanguage R I, m≤w.length)
    (hκ : ∀ A w, w∈K A → w.length≤κ) : m≤κ := by
  obtain ⟨w,A,hA,hw⟩ := hne
  have hx := leastClosed_subset R hK.1 A hw
  have hneK : (K A).Nonempty := by
    by_contra hn
    have he : K A=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,finite_empty_closure _ hf] at hx
    exact hx
  obtain ⟨e,he⟩ := hneK
  have heL := (spp_iff R I _).mp hK
  exact (hmin e (heL.2 A hA (subset_closure _ _ he))).trans (hκ A e he)

theorem finite_language_frame_minimum
    (R : MixedRules N α) (I : Set N) (C : N → Set (Context α))
    (obs : Word α → M) (τ : N → M)
    (hC : SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hf : (grammarLanguage R I).Finite)
    (hne : ∃ w∈grammarLanguage R I, w≠[])
    (hinfinite : ∀ A w, w∈fiber obs (τ A) → w≠[] → ¬ (fiber obs (τ A)).Finite)
    (m ρ ell : Nat) (hmin : ∀ w∈grammarLanguage R I, m≤w.length)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hell : ∀ A c, c∈C A → c.1.length+c.2.length≤ell) : m≤ρ+ell := by
  obtain ⟨w,⟨A,hA,hw⟩,hwn⟩ := hne
  obtain ⟨k,hk,_⟩ := minimum_node_cost R A w hw
  obtain ⟨B,p,q,y,hr,hy,hyn,hylen⟩ := reachable_short_nonempty_node R I ρ hρ
    k A [] [] w (ReachingContext.root A hA) hk hwn
  have hyX := leastClosed_subset R hC.1 B hy
  have hCne : (C B).Nonempty := by
    by_contra hn
    have he : C B=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hsub : fiber obs (τ B) ⊆ (fun v : Word α => p++v++q) ⁻¹' grammarLanguage R I := by
      intro v hv
      apply reaching_context_sound R I _ hC hr v
      exact ⟨by simp [he,exemplars],hv⟩
    have hinj : Function.Injective (fun v : Word α => p++v++q) := by
      intro a b hab
      exact List.append_cancel_right (List.append_cancel_left (by simpa only [List.append_assoc] using hab))
    exact hinfinite B y hyX.2 hyn ((hf.preimage hinj.injOn).subset hsub)
  obtain ⟨c,hc⟩ := hCne
  have hl := hmin _ (hyX.1 c hc)
  have hh := hell B c hc
  simp only [List.length_append] at hl
  omega

end KuriyamaMathlib
