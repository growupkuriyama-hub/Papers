import KuriyamaMathlib.CFG.AncestorHistory
import KuriyamaMathlib.CFG.DerivationCut

/-! Constructive pumping with genuine reaching contexts. The bound uses
maximum RHS length and the finite nonterminal alphabet. Minimum derivation
cost removes epsilon-only loops, without assuming the language is finite. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def LargeChild (R : MixedRules N α) (rhs : List (MixedSymbol N α))
    (w : Word α) (n B : Nat) : Prop :=
  ∃ (pre post : List (MixedSymbol N α)) (A : N) (l x r : Word α) (a k c : Nat),
    rhs = pre ++ Sum.inl A :: post ∧ w = l ++ x ++ r ∧
    n = a + k + c + 1 ∧ B < x.length ∧
    CostDerives R pre l a ∧ NodeCost R A x k ∧ CostDerives R post r c

theorem costDerives_large_child (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) (B : Nat)
    (h : rhs.length * max B 1 < w.length) :
    LargeChild R rhs w n B := by
  induction d with
  | nil => simp at h
  | @terminal a rhs w n d ih =>
    have ht : rhs.length * max B 1 < w.length := by
      simp only [List.length_cons,Nat.succ_mul] at h
      have hh : 1 ≤ max B 1 := Nat.le_max_right _ _
      omega
    obtain ⟨pre,post,A,l,x,r,c,k,e,hr,hw,hn,hx,dl,dx,dr⟩ := ih ht
    exact ⟨Sum.inr a::pre,post,A,a::l,x,r,c,k,e,
      by simp only [List.cons_append,hr],
      by simpa only [List.cons_append] using congrArg (List.cons a) hw,
      hn,hx,CostDerives.terminal a dl,dx,dr⟩
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    by_cases hx : B < x.length
    · exact ⟨[],rest,A,[],x,y,0,n,m,rfl,rfl,by omega,hx,
        CostDerives.nil,⟨body,hr,dh⟩,dt⟩
    · have ht : rest.length * max B 1 < y.length := by
        simp only [List.length_cons,Nat.succ_mul,List.length_append] at h
        have hh : x.length ≤ max B 1 := (Nat.le_of_not_gt hx).trans (Nat.le_max_left _ _)
        omega
      obtain ⟨pre,post,C,l,z,r,a,k,c,he,hw,hn,hz,dl,dz,dr⟩ := ihTail ht
      exact ⟨Sum.inl A::pre,post,C,x++l,z,r,n+a+1,k,c,
        by simp only [List.cons_append,he],
        by simpa only [List.append_assoc] using congrArg (fun t => x++t) hw,
        by omega,hz,CostDerives.nonterminal A hr dh dl,dz,dr⟩

def ReachablePump (R : MixedRules N α) (I : Set N) (w : Word α) : Prop :=
  ∃ (A : N) (p q l r y : Word α),
    ReachingContext R I A p q ∧ LocalContext R A A l r ∧
    y ∈ LeastClosedLanguage R A ∧
    w = p ++ (l ++ y ++ r) ++ q ∧ 0 < l.length + r.length

theorem ReachablePump.pumped {R : MixedRules N α} {I : Set N}
    {w : Word α} (h : ReachablePump R I w) :
    ∃ (A : N) (p q l r y : Word α),
      w = p++(l++y++r)++q ∧ 0 < l.length+r.length ∧
      ReachingContext R I A p q ∧ LocalContext R A A l r ∧
      y ∈ LeastClosedLanguage R A ∧
      ∀ t, p++pumpWord l r y t++q ∈ grammarLanguage R I := by
  obtain ⟨A,p,q,l,r,y,hr,hl,hy,he,hpos⟩ := h
  exact ⟨A,p,q,l,r,y,he,hpos,hr,hl,hy,fun t =>
    reaching_context_sound R I _ (leastClosed_spp R I) hr _
      (localContext_pump R hl hy t)⟩

theorem repeat_produces_pump (R : MixedRules N α) (I : Set N)
    (root A : N) (hroot : root ∈ I)
    (p q x : Word α) (c k : Nat) (visited : Finset N)
    (hist : AncestorHistory R root A p q c visited)
    (bottom : NodeCost R A x k) (hA : A ∈ visited)
    (hmin : ∀ j, NodeCost R root (p++x++q) j → c+k≤j) :
    ReachablePump R I (p++x++q) := by
  obtain ⟨p₀,q₀,l,r,c₀,d,ho,hi,hd,hp,hq,hc⟩ := hist A hA
  have he : p++x++q = p₀++(l++x++r)++q₀ := by
    rw [hp,hq]
    simp only [List.append_assoc]
  have hpos : 0 < l.length+r.length := by
    by_contra hn
    have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
    have hr : r=[] := List.length_eq_zero_iff.mp (by omega)
    have hb := costContext_plug R ho bottom
    have hb' : NodeCost R root (p++x++q) (c₀+k) := by
      rw [he,hl,hr,List.nil_append,List.append_nil]
      exact hb
    have hle := hmin _ hb'
    omega
  exact ⟨A,p₀,q₀,l,r,x,
    by simpa using costContext_reach R I ho (ReachingContext.root root hroot),
    costContext_local R hi,nodeCost_mem R bottom,he,hpos⟩

theorem long_derivation_pump [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N) (ρ : Nat)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (root : N) (hroot : root ∈ I) :
    ∀ (fuel : Nat) (A : N) (p q x : Word α) (c k : Nat) (visited : Finset N),
      visited.card+fuel=Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A x k →
      (max ρ 1)^fuel < x.length →
      (∀ j, NodeCost R root (p++x++q) j → c+k≤j) →
      ReachablePump R I (p++x++q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A p q x c k visited hcard outer hist bottom hlen hmin
    by_cases hA : A ∈ visited
    · exact repeat_produces_pump R I root A hroot p q x c k visited hist bottom hA hmin
    · have hcount : (insert A visited).card ≤ Fintype.card N := by
        simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
      have he : (insert A visited).card = visited.card+1 := by simp [hA]
      omega
  | succ fuel ih =>
    intro A p q x c k visited hcard outer hist bottom hlen hmin
    by_cases hA : A ∈ visited
    · exact repeat_produces_pump R I root A hroot p q x c k visited hist bottom hA hmin
    · obtain ⟨rhs,hr,dd⟩ := bottom
      let B := (max ρ 1)^fuel
      have hB : 1 ≤ B := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right ρ 1)) _
      have hcap : rhs.length * max B 1 ≤ (max ρ 1)^(fuel+1) := by
        rw [max_eq_left hB,pow_succ,Nat.mul_comm B]
        exact Nat.mul_le_mul_right B ((hρ A rhs hr).trans (Nat.le_max_left _ _))
      obtain ⟨pre,post,C,l,z,r,a,k',b,he,hw,hk,hz,dl,dz,dr⟩ :=
        costDerives_large_child R dd B (hcap.trans_lt hlen)
      have hr' : R A (pre++Sum.inl C::post) := he ▸ hr
      have hi : (insert A visited).card = visited.card+1 := by simp [hA]
      have hword : (p++l)++z++(r++q) = p++x++q := by
        rw [hw]
        simp only [List.append_assoc]
      have hh := ih C (p++l) (r++q) z (c+a+b+1) k' (insert A visited)
        (by omega) (CostContext.child outer hr' dl dr)
        (ancestorHistory_child R root A C p q l r c a b pre post visited outer hist hr' dl dr)
        dz hz (fun j hj => by
          have hj' : NodeCost R root (p++x++q) j := hword ▸ hj
          have hh := hmin j hj'
          omega)
      exact hword ▸ hh

theorem reachable_pumping [Fintype N]
    (R : MixedRules N α) (I : Set N) (ρ : Nat)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) (w : Word α)
    (hw : w ∈ grammarLanguage R I)
    (hlen : (max ρ 1)^(Fintype.card N) < w.length) :
    ReachablePump R I w := by
  classical
  obtain ⟨A,hA,hw⟩ := hw
  obtain ⟨k,d,hmin⟩ := minimum_node_cost R A w hw
  have h := long_derivation_pump R I ρ hρ A hA (Fintype.card N) A [] [] w 0 k ∅
    (by simp) CostContext.root (ancestorHistory_empty R A) d hlen
    (fun j hj => by simpa using hmin j (by simpa [NodeCost] using hj))
  simpa using h

end KuriyamaMathlib
