import KuriyamaMathlib.CFG.WeightedHistory

/-! Marked pumping without normal-form conversion. A repeated label
is recorded only across an edge that discards a positive mark.
Derivation cost handles arbitrarily long zero-mark chains. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem weighted_descent [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N)
    (weight : α → Nat) (hweight : ∀ a, weight a ≤ 1)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (root : N) (hroot : root ∈ I) :
    ∀ (k fuel : Nat) (A : N) (p q x : Word α) (c : Nat)
      (visited : Finset N),
      visited.card+fuel=Fintype.card N →
      CostContext R root A p q c →
      WeightedHistory R weight root A p q c visited →
      NodeCost R A x k →
      (max ρ 1)^fuel < wordWeight weight x →
      WeightedPump R I weight (p++x++q) (wordWeight weight (p++x++q)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro fuel A p q x c visited hcard outer hist bottom hlen
    by_cases hA : A ∈ visited
    · exact weighted_repeat R I weight root A hroot p q x c k visited hist bottom hA
    cases fuel with
    | zero =>
      have hc : (insert A visited).card ≤ Fintype.card N := by
        simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
      have he : (insert A visited).card = visited.card+1 := by simp [hA]
      omega
    | succ fuel =>
      obtain ⟨rhs,hr,dd⟩ := bottom
      let B := (max ρ 1)^fuel
      have hB : 1 ≤ B := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right ρ 1)) _
      have hcap : rhs.length * max B 1 ≤ (max ρ 1)^(fuel+1) := by
        rw [max_eq_left hB,pow_succ,Nat.mul_comm B]
        exact Nat.mul_le_mul_right B ((hρ A rhs hr).trans (Nat.le_max_left _ _))
      obtain ⟨pre,post,C,l,z,r,a,j,b,he,hw,hk,hz,dl,dz,dr⟩ :=
        costDerives_weighted_large_child R weight hweight dd B (hcap.trans_lt hlen)
      have hr' : R A (pre++Sum.inl C::post) := he ▸ hr
      have hword : (p++l)++z++(r++q)=p++x++q := by
        rw [hw]
        simp only [List.append_assoc]
      have hnext : CostContext R root C (p++l) (r++q) (c+a+b+1) :=
        CostContext.child outer hr' dl dr
      by_cases hpos : 0 < wordWeight weight l + wordWeight weight r
      · have hi : (insert A visited).card = visited.card+1 := by simp [hA]
        have hh := ih j (by omega) fuel C (p++l) (r++q) z (c+a+b+1)
          (insert A visited) (by omega) hnext
          (weightedHistory_branch R weight root A C p q l r c a b pre post visited
            outer hist hr' dl dr hpos) dz hz
        exact hword ▸ hh
      · have hEq : wordWeight weight x = wordWeight weight z := by
          rw [hw]
          simp only [wordWeight_append]
          omega
        have hh := ih j (by omega) (fuel+1) C (p++l) (r++q) z (c+a+b+1)
          visited hcard hnext
          (weightedHistory_step R weight root A C p q l r c a b pre post visited
            hist hr' dl dr) dz (hEq ▸ hlen)
        exact hword ▸ hh

theorem reachingContext_compose (R : MixedRules N α) (I : Set N)
    {A B : N} {p q l r : Word α}
    (ho : ReachingContext R I A p q) (hi : LocalContext R A B l r) :
    ReachingContext R I B (p++l) (r++q) := by
  change ReachingContext R ({A} : Set N) B l r at hi
  induction hi with
  | root C hC =>
    have he : C=A := Set.mem_singleton_iff.mp hC
    subst C
    simpa using ho
  | child C D l₀ r₀ l₁ r₁ pre post h hr hl hy ih =>
    have hh := ReachingContext.child C D (p++l₀) (r₀++q) l₁ r₁ pre post ih hr hl hy
    simpa only [List.append_assoc] using hh

/-- Letter-weighted Ogden pumping, with a bounded marked region.
For arbitrary position markings use a tagged alphabet and erase
tags; that transfer is deliberately separate. -/
theorem weighted_ogden [Fintype N]
    (R : MixedRules N α) (I : Set N)
    (weight : α → Nat) (hweight : ∀ a, weight a ≤ 1)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (w : Word α) (hw : w ∈ grammarLanguage R I)
    (hlen : (max ρ 1)^(Fintype.card N) < wordWeight weight w) :
    WeightedPump R I weight w ((max ρ 1)^(Fintype.card N+1)) := by
  classical
  obtain ⟨A,hA,ha⟩ := hw
  obtain ⟨k,d,_⟩ := minimum_node_cost R A w ha
  let B := (max ρ 1)^(Fintype.card N)
  have hB : 1 ≤ B := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right ρ 1)) _
  obtain ⟨C,p,q,x,c,j,hctx,dx,he,hlo,hhi⟩ :=
    weighted_bounded_region R weight hweight ρ B hB hρ k A w d hlen
  have h := weighted_descent R ({C} : Set N) weight hweight ρ hρ C (by simp)
    j (Fintype.card N) C [] [] x 0 ∅ (by simp) CostContext.root
    (weightedHistory_empty R weight C) dx hlo
  have h' : WeightedPump R ({C} : Set N) weight x (wordWeight weight x) := by
    simpa using h
  obtain ⟨E,p',q',l,r,y,hr,hl,hy,hx,hpos,hbound⟩ := h'
  have ho : ReachingContext R I C p q := by
    simpa using costContext_reach R I hctx (ReachingContext.root A hA)
  refine ⟨E,p++p',q'++q,l,r,y,reachingContext_compose R I ho hr,hl,hy,?_,hpos,?_⟩
  · rw [he,hx]
    simp only [List.append_assoc]
  · have hb := hbound.trans hhi
    rw [pow_succ,Nat.mul_comm]
    exact hb

theorem WeightedPump.pumped {R : MixedRules N α} {I : Set N}
    {weight : α → Nat} {w : Word α} {bound : Nat}
    (h : WeightedPump R I weight w bound) :
    ∃ (A : N) (p q l r y : Word α),
      w=p++(l++y++r)++q ∧
      0 < wordWeight weight l + wordWeight weight r ∧
      wordWeight weight (l++y++r) ≤ bound ∧
      ReachingContext R I A p q ∧ LocalContext R A A l r ∧
      y ∈ LeastClosedLanguage R A ∧
      ∀ t, p++pumpWord l r y t++q ∈ grammarLanguage R I := by
  obtain ⟨A,p,q,l,r,y,hr,hl,hy,he,hpos,hbound⟩ := h
  exact ⟨A,p,q,l,r,y,he,hpos,hbound,hr,hl,hy,fun t =>
    reaching_context_sound R I _ (leastClosed_spp R I) hr _
      (localContext_pump R hl hy t)⟩

end KuriyamaMathlib
