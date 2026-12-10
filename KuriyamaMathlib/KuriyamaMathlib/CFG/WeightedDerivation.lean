import KuriyamaMathlib.CFG.ReachablePumping

/-! Letter-weighted derivation descent. This is the arithmetic and
one-step extraction layer for marked-position pumping. A Boolean
marking is obtained by choosing weights 0 or 1 (or by tagging letters
before projection). No pumping lemma is assumed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def wordWeight (weight : α → Nat) (w : Word α) : Nat :=
  (w.map weight).sum

@[simp] theorem wordWeight_nil (weight : α → Nat) :
    wordWeight weight [] = 0 := rfl

@[simp] theorem wordWeight_cons (weight : α → Nat) (a : α) (w : Word α) :
    wordWeight weight (a::w) = weight a + wordWeight weight w := rfl

@[simp] theorem wordWeight_append (weight : α → Nat) (x y : Word α) :
    wordWeight weight (x++y) = wordWeight weight x + wordWeight weight y := by
  simp [wordWeight,List.map_append,List.sum_append]

theorem wordWeight_le_length (weight : α → Nat)
    (hweight : ∀ a, weight a ≤ 1) (w : Word α) :
    wordWeight weight w ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [wordWeight_cons,List.length_cons]
    have ha := hweight a
    omega

def WeightedLargeChild (R : MixedRules N α) (weight : α → Nat)
    (rhs : List (MixedSymbol N α)) (w : Word α) (n B : Nat) : Prop :=
  ∃ (pre post : List (MixedSymbol N α)) (A : N) (l x r : Word α) (a k c : Nat),
    rhs = pre ++ Sum.inl A :: post ∧ w = l ++ x ++ r ∧
    n = a + k + c + 1 ∧ B < wordWeight weight x ∧
    CostDerives R pre l a ∧ NodeCost R A x k ∧ CostDerives R post r c

theorem costDerives_weighted_large_child (R : MixedRules N α)
    (weight : α → Nat) (hweight : ∀ a, weight a ≤ 1)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) (B : Nat)
    (h : rhs.length * max B 1 < wordWeight weight w) :
    WeightedLargeChild R weight rhs w n B := by
  induction d with
  | nil => simp at h
  | @terminal a rhs w n d ih =>
    have ht : rhs.length * max B 1 < wordWeight weight w := by
      simp only [List.length_cons,Nat.succ_mul,wordWeight_cons] at h
      have hh : 1 ≤ max B 1 := Nat.le_max_right _ _
      have ha := hweight a
      omega
    obtain ⟨pre,post,A,l,x,r,c,k,e,hr,hw,hn,hx,dl,dx,dr⟩ := ih ht
    exact ⟨Sum.inr a::pre,post,A,a::l,x,r,c,k,e,
      by simp only [List.cons_append,hr],
      by simpa only [List.cons_append] using congrArg (List.cons a) hw,
      hn,hx,CostDerives.terminal a dl,dx,dr⟩
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    by_cases hx : B < wordWeight weight x
    · exact ⟨[],rest,A,[],x,y,0,n,m,rfl,rfl,by omega,hx,
        CostDerives.nil,⟨body,hr,dh⟩,dt⟩
    · have ht : rest.length * max B 1 < wordWeight weight y := by
        simp only [List.length_cons,Nat.succ_mul,wordWeight_append] at h
        have hh : wordWeight weight x ≤ max B 1 :=
          (Nat.le_of_not_gt hx).trans (Nat.le_max_left _ _)
        omega
      obtain ⟨pre,post,C,l,z,r,a,k,c,he,hw,hn,hz,dl,dz,dr⟩ := ihTail ht
      exact ⟨Sum.inl A::pre,post,C,x++l,z,r,n+a+1,k,c,
        by simp only [List.cons_append,he],
        by simpa only [List.append_assoc] using congrArg (fun t => x++t) hw,
        by omega,hz,CostDerives.nonterminal A hr dh dl,dz,dr⟩

/-- Genuine bounded marked region, with no assumptions on ambiguity or
epsilon productions. Descend until the first chosen node below the
upper threshold, retaining a lower bound on its marked yield. -/
theorem weighted_bounded_region (R : MixedRules N α)
    (weight : α → Nat) (hweight : ∀ a, weight a ≤ 1)
    (ρ B : Nat) (hB : 1 ≤ B)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    ∀ (k : Nat) (A : N) (w : Word α), NodeCost R A w k →
      B < wordWeight weight w →
      ∃ C p q x c j, CostContext R A C p q c ∧ NodeCost R C x j ∧
        w=p++x++q ∧ B < wordWeight weight x ∧
        wordWeight weight x ≤ max ρ 1 * B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A w d hw
    by_cases hb : wordWeight weight w ≤ max ρ 1 * B
    · exact ⟨A,[],[],w,0,k,CostContext.root,d,by simp,hw,hb⟩
    · obtain ⟨rhs,hr,dd⟩ := d
      have hcap : rhs.length * max B 1 ≤ max ρ 1 * B := by
        rw [max_eq_left hB]
        exact Nat.mul_le_mul_right B ((hρ A rhs hr).trans (Nat.le_max_left _ _))
      obtain ⟨pre,post,C,l,x,r,a,j,b,he,hw',hk,hx,dl,dx,dr⟩ :=
        costDerives_weighted_large_child R weight hweight dd B
          (hcap.trans_lt (Nat.lt_of_not_ge hb))
      obtain ⟨E,p,q,z,c,t,hctx,dt,hz,hlo,hhi⟩ :=
        ih j (by omega) C x dx hx
      have hr' : R A (pre++Sum.inl C::post) := he ▸ hr
      have outer : ReachingContext R ({A} : Set N) C l r := by
        simpa [LocalContext] using
          costContext_local R (CostContext.child (CostContext.root (R := R) (A := A)) hr' dl dr)
      -- Concatenation of cost contexts is supplied by the next lemma
      -- below; using a direct induction avoids a new grammar assumption.
      have compose : ∀ {C E : N} {p q : Word α} {c : Nat},
          CostContext R C E p q c →
          ∀ {l r : Word α} {b : Nat}, CostContext R A C l r b →
            CostContext R A E (l++p) (q++r) (b+c) := by
        intro C E p q c h
        induction h with
        | root => intro l r b h; simpa using h
        | @child X Y p q l' r' c n m pre' post' h hr'' dl' dr' ih' =>
          intro l r b houter
          have hh := CostContext.child (ih' houter) hr'' dl' dr'
          simpa only [List.append_assoc,Nat.add_assoc] using hh
      have hc := compose hctx (CostContext.child (CostContext.root (R := R) (A := A)) hr' dl dr)
      refine ⟨E,l++p,q++r,z,(0+a+b+1)+c,t,?_,dt,?_,hlo,hhi⟩
      · simpa only [List.nil_append,List.append_nil] using hc
      · rw [hw',hz]
        simp only [List.append_assoc]

end KuriyamaMathlib
