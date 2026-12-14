import KuriyamaMathlib.CFG.WeightedOgden
import KuriyamaMathlib.CFG.DerivationCut

/-! A distinguished terminal spine in an actual successful CFG
derivation. Every step retains the sentential form and successful
off-spine siblings. No normal form or unambiguity is assumed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def LocatedLetter (R : MixedRules N α) (rhs : List (MixedSymbol N α))
    (w : Word α) (n : Nat) (m : α) : Prop :=
  ∃ (pre post : List (MixedSymbol N α)) (s : MixedSymbol N α)
    (l x r : Word α) (a b c : Nat),
    rhs=pre++s::post ∧ w=l++x++r ∧ n=a+b+c ∧ m∈x ∧
    CostDerives R pre l a ∧ CostDerives R [s] x b ∧ CostDerives R post r c

theorem costDerives_locate_letter (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) (m : α) (hm : m∈w) :
    LocatedLetter R rhs w n m := by
  induction d with
  | nil => simp at hm
  | @terminal a rhs w n dt ih =>
    rcases List.mem_cons.mp hm with h | h
    · exact ⟨[],rhs,Sum.inr a,[],[a],w,0,0,n,rfl,rfl,by omega,
        by simp [h],CostDerives.nil,CostDerives.terminal a CostDerives.nil,dt⟩
    · obtain ⟨pre,post,s,l,x,r,a₀,b,c,he,hw,hn,hx,dl,dx,dr⟩ := ih h
      exact ⟨Sum.inr a::pre,post,s,a::l,x,r,a₀,b,c,
        by simp only [List.cons_append,he],
        by simpa only [List.cons_append] using congrArg (List.cons a) hw,
        hn,hx,CostDerives.terminal a dl,dx,dr⟩
  | @nonterminal A body rest x y n k hr dh dt ihHead ihTail =>
    rcases List.mem_append.mp hm with h | h
    · exact ⟨[],rest,Sum.inl A,[],x,y,0,n+1,k,rfl,rfl,by omega,h,
        CostDerives.nil,costDerives_singleton R A hr dh,dt⟩
    · obtain ⟨pre,post,s,l,z,r,a,b,c,he,hw,hn,hz,dl,dz,dr⟩ := ihTail h
      exact ⟨Sum.inl A::pre,post,s,x++l,z,r,n+a+1,b,c,
        by simp only [List.cons_append,he],
        by simpa only [List.append_assoc] using congrArg (fun t => x++t) hw,
        by omega,hz,CostDerives.nonterminal A hr dh dl,dz,dr⟩

/-- A path to a distinguished terminal occurrence, with its exact
left and right terminal yields. Each edge uses actual grammar rules. -/
inductive MarkerSpine (R : MixedRules N α) (m : α) :
    N → Word α → Word α → Prop
  | stop (A : N) (pre post : List (MixedSymbol N α)) (l r : Word α)
      (hr : R A (pre++Sum.inr m::post))
      (hl : RhsRealizes (LeastClosedLanguage R) pre l)
      (hy : RhsRealizes (LeastClosedLanguage R) post r) :
      MarkerSpine R m A l r
  | step (A B : N) (pre post : List (MixedSymbol N α)) (l r x y : Word α)
      (hr : R A (pre++Sum.inl B::post))
      (hl : RhsRealizes (LeastClosedLanguage R) pre l)
      (hy : RhsRealizes (LeastClosedLanguage R) post r)
      (inner : MarkerSpine R m B x y) :
      MarkerSpine R m A (l++x) (y++r)

theorem node_marker_spine (R : MixedRules N α) (m : α) :
    ∀ k A w, NodeCost R A w k → m∈w →
      ∃ l r, w=l++[m]++r ∧ MarkerSpine R m A l r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A w hd hm
    obtain ⟨rhs,hr,d⟩ := hd
    obtain ⟨pre,post,s,l,x,r,a,b,c,he,hw,hn,hx,dl,dx,dr⟩ :=
      costDerives_locate_letter R d m hm
    have hr' : R A (pre++s::post) := he ▸ hr
    have hleft := costDerives_realizes R _ (leastClosed_closed R) dl
    have hright := costDerives_realizes R _ (leastClosed_closed R) dr
    cases s with
    | inr t =>
      obtain ⟨rfl,_⟩ := costDerives_one_terminal R t x b dx
      have ht : m=t := by simpa using hx
      subst t
      exact ⟨l,r,hw,MarkerSpine.stop A pre post l r hr' hleft hright⟩
    | inl B =>
      obtain ⟨j,dj,hj⟩ := costDerives_one_nonterminal R B x b dx
      obtain ⟨p,q,hx',hs⟩ := ih j (by omega) B x dj hx
      exact ⟨l++p,q++r,by rw [hw,hx']; simp only [List.append_assoc],
        MarkerSpine.step A B pre post l r p q hr' hleft hright hs⟩

theorem yield_marker_spine (R : MixedRules N α) (A : N) (w : Word α)
    (hw : w∈LeastClosedLanguage R A) (m : α) (hm : m∈w) :
    ∃ l r, w=l++[m]++r ∧ MarkerSpine R m A l r := by
  obtain ⟨k,d,_⟩ := minimum_node_cost R A w hw
  exact node_marker_spine R m k A w d hm

theorem MarkerSpine.yield {R : MixedRules N α} {m : α}
    {A : N} {l r : Word α} (h : MarkerSpine R m A l r) :
    l++[m]++r∈LeastClosedLanguage R A := by
  induction h with
  | stop A pre post l r hr hl hy =>
    apply leastClosed_closed R A
    refine ⟨pre++Sum.inr m::post,hr,?_⟩
    have ht : RhsRealizes (LeastClosedLanguage R) (Sum.inr m::post) ([m]++r) :=
      ⟨r,rfl,hy⟩
    simpa only [List.append_assoc] using
      rhs_realizes_append (LeastClosedLanguage R) pre (Sum.inr m::post) l ([m]++r) hl ht
  | step A B pre post l r x y hr hl hy hinner ih =>
    apply leastClosed_closed R A
    refine ⟨pre++Sum.inl B::post,hr,?_⟩
    have ht : RhsRealizes (LeastClosedLanguage R) (Sum.inl B::post) ((x++[m]++y)++r) :=
      ⟨x++[m]++y,r,rfl,ih,hy⟩
    simpa only [List.append_assoc] using
      rhs_realizes_append (LeastClosedLanguage R) pre (Sum.inl B::post) l _ hl ht

/-- Extract the terminal-emitting bottom node while preserving a
genuine reaching context, independently of the other branches. -/
theorem MarkerSpine.bottom {R : MixedRules N α} {m : α}
    {A : N} {l r : Word α} (h : MarkerSpine R m A l r) :
    ∃ B p q x y pre post,
      LocalContext R A B p q ∧ R B (pre++Sum.inr m::post) ∧
      RhsRealizes (LeastClosedLanguage R) pre x ∧
      RhsRealizes (LeastClosedLanguage R) post y ∧
      l=p++x ∧ r=y++q := by
  induction h with
  | stop A pre post l r hr hl hy =>
    exact ⟨A,[],[],l,r,pre,post,ReachingContext.root A (by simp),
      hr,hl,hy,by simp,by simp⟩
  | step A B pre post l r x y hr hl hy hinner ih =>
    obtain ⟨D,p,q,s,t,pre',post',hc,hr',hs,ht,hx,hy'⟩ := ih
    have hstep : LocalContext R A B l r := by
      have hh := ReachingContext.child A B [] [] l r pre post
        (ReachingContext.root A (by simp : A ∈ ({A} : Set N))) hr hl hy
      simpa [LocalContext] using hh
    refine ⟨D,l++p,q++r,s,t,pre',post',
      reachingContext_compose R {A} hstep hc,hr',hs,ht,?_,?_⟩
    · rw [hx,List.append_assoc]
    · rw [hy',List.append_assoc]

end KuriyamaMathlib
