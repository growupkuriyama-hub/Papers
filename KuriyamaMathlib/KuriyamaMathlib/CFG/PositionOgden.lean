import KuriyamaMathlib.CFG.WeightedOgden

/-! Arbitrary position marking by tagging the terminal alphabet.
The nonterminal alphabet and the RHS length budget are unchanged.
Both lifting and erasure are proved from the existing derivation
semantics; no closure theorem for CFLs is assumed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def eraseTag : MixedSymbol N (α × Bool) → MixedSymbol N α
  | .inl A => .inl A
  | .inr a => .inr a.1

def taggedRules (R : MixedRules N α) : MixedRules N (α × Bool) :=
  fun A rhs => R A (rhs.map eraseTag)

def tagWeight (a : α × Bool) : Nat := if a.2 then 1 else 0

theorem tagWeight_le_one (a : α × Bool) : tagWeight a ≤ 1 := by
  cases a with
  | mk a b => cases b <;> simp [tagWeight]

theorem map_split_of_eq {β : Type*} (f : β → α)
    (z : List β) (x y : List α) (h : z.map f=x++y) :
    ∃ s t, z=s++t ∧ s.map f=x ∧ t.map f=y := by
  induction x generalizing z with
  | nil => exact ⟨[],z,rfl,rfl,by simpa using h⟩
  | cons a x ih =>
    cases z with
    | nil => simp at h
    | cons b z =>
      have he : f b=a ∧ z.map f=x++y := List.cons.inj h
      obtain ⟨s,t,hst,hs,ht⟩ := ih z he.2
      exact ⟨b::s,t,by simp only [List.cons_append,hst],
        by simp [he.1,hs],ht⟩

theorem tagged_cost_lift (R : MixedRules N α)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) (z : Word (α × Bool)) (hz : z.map Prod.fst=w) :
    ∃ body : List (MixedSymbol N (α × Bool)),
      body.map eraseTag=rhs ∧ CostDerives (taggedRules R) body z n := by
  induction d generalizing z with
  | nil =>
    cases z with
    | nil => exact ⟨[],rfl,CostDerives.nil⟩
    | cons a z => simp at hz
  | @terminal a rhs w n d ih =>
    cases z with
    | nil => simp at hz
    | cons b z =>
      have he : b.1=a ∧ z.map Prod.fst=w := List.cons.inj hz
      obtain ⟨body,hbody,hd⟩ := ih z he.2
      exact ⟨Sum.inr b::body,by simp [eraseTag,he.1,hbody],CostDerives.terminal b hd⟩
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    obtain ⟨s,t,hst,hs,ht⟩ := map_split_of_eq Prod.fst z x y hz
    obtain ⟨body',hb,hd⟩ := ihHead s hs
    obtain ⟨rest',hr',ht'⟩ := ihTail t ht
    have hRule : taggedRules R A body' := by
      change R A (body'.map eraseTag)
      rw [hb]
      exact hr
    exact ⟨Sum.inl A::rest',by simp [eraseTag,hr'],hst.symm ▸
      CostDerives.nonterminal A hRule hd ht'⟩

theorem tagged_cost_erase (R : MixedRules N α)
    {rhs : List (MixedSymbol N (α × Bool))} {z : Word (α × Bool)} {n : Nat}
    (d : CostDerives (taggedRules R) rhs z n) :
    CostDerives R (rhs.map eraseTag) (z.map Prod.fst) n := by
  induction d with
  | nil => exact CostDerives.nil
  | terminal a d ih => exact CostDerives.terminal a.1 ih
  | nonterminal A hr dh dt ihHead ihTail =>
    simpa only [List.map_cons,eraseTag,List.map_append] using
      CostDerives.nonterminal (R := R) A hr ihHead ihTail

theorem tagged_yield_iff (R : MixedRules N α) (A : N) (z : Word (α × Bool)) :
    z ∈ LeastClosedLanguage (taggedRules R) A ↔
      z.map Prod.fst ∈ LeastClosedLanguage R A := by
  rw [← costNodeLanguage_eq_least,← costNodeLanguage_eq_least]
  constructor
  · rintro ⟨rhs,n,hr,hd⟩
    exact ⟨rhs.map eraseTag,n,hr,tagged_cost_erase R hd⟩
  · rintro ⟨rhs,n,hr,hd⟩
    obtain ⟨body,hbody,hder⟩ := tagged_cost_lift R hd z rfl
    refine ⟨body,n,?_,hder⟩
    change R A (body.map eraseTag)
    rw [hbody]
    exact hr

theorem tagged_language_iff (R : MixedRules N α) (I : Set N) (z : Word (α × Bool)) :
    z ∈ grammarLanguage (taggedRules R) I ↔ z.map Prod.fst ∈ grammarLanguage R I := by
  constructor
  · rintro ⟨A,hA,hw⟩
    exact ⟨A,hA,(tagged_yield_iff R A z).mp hw⟩
  · rintro ⟨A,hA,hw⟩
    exact ⟨A,hA,(tagged_yield_iff R A z).mpr hw⟩

theorem tagged_rhs_realizes_erase (R : MixedRules N α)
    (rhs : List (MixedSymbol N (α × Bool))) (z : Word (α × Bool))
    (h : RhsRealizes (LeastClosedLanguage (taggedRules R)) rhs z) :
    RhsRealizes (LeastClosedLanguage R) (rhs.map eraseTag) (z.map Prod.fst) := by
  induction rhs generalizing z with
  | nil =>
    have he : z=[] := h
    subst z
    rfl
  | cons a rhs ih =>
    cases a with
    | inr a =>
      obtain ⟨y,rfl,hy⟩ := h
      exact ⟨y.map Prod.fst,rfl,ih y hy⟩
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := h
      exact ⟨x.map Prod.fst,y.map Prod.fst,(by simp only [List.map_append]),
        (tagged_yield_iff R A x).mp hx,ih y hy⟩

theorem tagged_reach_erase (R : MixedRules N α) (I : Set N)
    {A : N} {p q : Word (α × Bool)}
    (h : ReachingContext (taggedRules R) I A p q) :
    ReachingContext R I A (p.map Prod.fst) (q.map Prod.fst) := by
  induction h with
  | root A hA => exact ReachingContext.root A hA
  | child A B p q l r pre post hp hr hl hy ih =>
    have hR : R A (pre.map eraseTag++Sum.inl B::post.map eraseTag) := by
      simpa only [taggedRules,List.map_append,List.map_cons,eraseTag] using hr
    have hh := ReachingContext.child A B (p.map Prod.fst) (q.map Prod.fst)
      (l.map Prod.fst) (r.map Prod.fst) (pre.map eraseTag) (post.map eraseTag)
      ih hR (tagged_rhs_realizes_erase R pre l hl) (tagged_rhs_realizes_erase R post r hy)
    simpa only [List.map_append] using hh

theorem tagged_rhs_bound (R : MixedRules N α) (ρ : Nat)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    ∀ A rhs, taggedRules R A rhs → rhs.length ≤ ρ := by
  intro A rhs hr
  simpa only [List.length_map] using hρ A (rhs.map eraseTag) hr

/-- Ogden pumping with arbitrary position marks represented by
a Boolean-tagged word. The result retains the actual untagged
reaching and repeated contexts, not only pumped language membership. -/
theorem position_ogden [Fintype N] (R : MixedRules N α) (I : Set N)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (z : Word (α × Bool)) (hz : z.map Prod.fst ∈ grammarLanguage R I)
    (hlen : (max ρ 1)^(Fintype.card N) < wordWeight tagWeight z) :
    ∃ (A : N) (p q l r y : Word (α × Bool)),
      z=p++(l++y++r)++q ∧
      0 < wordWeight tagWeight l + wordWeight tagWeight r ∧
      wordWeight tagWeight (l++y++r) ≤ (max ρ 1)^(Fintype.card N+1) ∧
      ReachingContext R I A (p.map Prod.fst) (q.map Prod.fst) ∧
      LocalContext R A A (l.map Prod.fst) (r.map Prod.fst) ∧
      y.map Prod.fst ∈ LeastClosedLanguage R A ∧
      ∀ t, p.map Prod.fst++pumpWord (l.map Prod.fst) (r.map Prod.fst) (y.map Prod.fst) t++
        q.map Prod.fst ∈ grammarLanguage R I := by
  obtain ⟨A,p,q,l,r,y,hr,hl,hy,he,hpos,hbound⟩ :=
    weighted_ogden (taggedRules R) I tagWeight tagWeight_le_one ρ
      (tagged_rhs_bound R ρ hρ) z ((tagged_language_iff R I z).mpr hz) hlen
  have ho := tagged_reach_erase R I hr
  have hi : LocalContext R A A (l.map Prod.fst) (r.map Prod.fst) :=
    tagged_reach_erase R {A} hl
  have hb := (tagged_yield_iff R A y).mp hy
  exact ⟨A,p,q,l,r,y,he,hpos,hbound,ho,hi,hb,fun t =>
    reaching_context_sound R I _ (leastClosed_spp R I) ho _
      (localContext_pump R hi hb t)⟩

end KuriyamaMathlib
