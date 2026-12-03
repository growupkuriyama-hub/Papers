import KuriyamaMathlib.CFG.ProductRefinement

/-! Refinement through an admissible subtype of pairs. In the typed
case admissibility is the coarse type equation. This prevents unused
incompatible pairs from introducing extra frame obligations. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

abbrev AllowedNT (ok : N → M → Prop) := {A : N × M // ok A.1 A.2}

def allowedErase {ok : N → M → Prop} :
    MixedSymbol (AllowedNT ok) α → MixedSymbol N α
  | .inl A => .inl A.val.1
  | .inr a => .inr a

def allowedRules (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop) :
    MixedRules (AllowedNT ok) α :=
  fun A rhs => R A.val.1 (rhs.map allowedErase) ∧
      A.val.2 = rhsType obs (fun B => B.val.2) e mul rhs

def allowedInitial (I : Set N) (ok : N → M → Prop) : Set (AllowedNT ok) :=
  {A | A.val.1 ∈ I}

theorem allowedRules_typed (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y)) :
    RuleFiberConsistent (allowedRules R obs e mul ok) obs (fun A => A.val.2) :=
  ruleFiberConsistent_of_types _ obs _ e mul hnil happend (fun _ _ hr => hr.2)

theorem allowed_erase_realizes {ok : N → M → Prop}
    (X : N → Set (Word α)) (Y : AllowedNT ok → Set (Word α))
    (hXY : ∀ A, Y A ⊆ X A.val.1) (rhs : List (MixedSymbol (AllowedNT ok) α))
    (w : Word α) (hw : RhsRealizes Y rhs w) :
    RhsRealizes X (rhs.map allowedErase) w := by
  induction rhs generalizing w with
  | nil => exact hw
  | cons s rhs ih =>
    cases s with
    | inr a =>
      rcases hw with ⟨t,rfl,ht⟩
      exact ⟨t,rfl,ih t ht⟩
    | inl A =>
      rcases hw with ⟨x,y,rfl,hx,hy⟩
      exact ⟨x,y,rfl,hXY A hx,ih y hy⟩

theorem allowed_family_closed (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (X : N → Set (Word α)) (hX : GrammarClosed R X) :
    GrammarClosed (allowedRules R obs e mul ok)
      (fun A => X A.val.1 ∩ fiber obs A.val.2) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  refine ⟨?_,?_⟩
  · exact hX A.val.1 ⟨rhs.map allowedErase,hr.1,
      allowed_erase_realizes X _ (fun _ _ hx => hx.1) rhs w hw⟩
  · exact allowedRules_typed R obs e mul ok hnil happend _
      (fun _ _ hx => hx.2) A rhs hr hw

theorem lift_allowed_derivation (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (obs w))
    {rhs : List (MixedSymbol N α)} {w : Word α} {k : Nat}
    (d : CostDerives R rhs w k) :
    ∃ r : List (MixedSymbol (AllowedNT ok) α), r.map allowedErase = rhs ∧
      rhsType obs (fun A => A.val.2) e mul r = obs w ∧
      CostDerives (allowedRules R obs e mul ok) r w k := by
  induction d with
  | nil => exact ⟨[],rfl,hnil.symm,CostDerives.nil⟩
  | @terminal a rhs w k d ih =>
    obtain ⟨r,hr,ht,hd⟩ := ih
    refine ⟨Sum.inr a::r,by simp [allowedErase,hr],?_,CostDerives.terminal a hd⟩
    change mul (obs [a]) (rhsType obs (fun A : AllowedNT ok => A.val.2) e mul r) =
      obs ([a]++w)
    rw [ht,happend]
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    obtain ⟨b,hb,hbt,db⟩ := ihHead
    obtain ⟨r,he,ht,dr⟩ := ihTail
    have hx : x ∈ LeastClosedLanguage R A :=
      leastClosed_closed R A ⟨body,hr,costDerives_realizes R _ (leastClosed_closed R) dh⟩
    let B : AllowedNT ok := ⟨(A,obs x),hOK A x hx⟩
    have hRule : allowedRules R obs e mul ok B b :=
      ⟨by change R A (b.map allowedErase); rw [hb]; exact hr,hbt.symm⟩
    refine ⟨Sum.inl B::r,by simp [allowedErase,B,he],?_,
      CostDerives.nonterminal B hRule db dr⟩
    change mul (obs x) (rhsType obs (fun A : AllowedNT ok => A.val.2) e mul r) =
      obs (x++y)
    rw [ht,happend]

theorem allowed_yield (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (obs w))
    (A : AllowedNT ok) :
    LeastClosedLanguage (allowedRules R obs e mul ok) A =
      LeastClosedLanguage R A.val.1 ∩ fiber obs A.val.2 := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (allowed_family_closed R obs e mul ok hnil happend _
      (leastClosed_closed R)) A
  · rintro w ⟨hw,ht⟩
    rw [← costNodeLanguage_eq_least] at hw
    obtain ⟨rhs,k,hr,hd⟩ := hw
    obtain ⟨r,he,hrt,dr⟩ := lift_allowed_derivation R obs e mul ok hnil happend hOK hd
    have hRule : allowedRules R obs e mul ok A r :=
      ⟨by rw [he]; exact hr,(show obs w = A.val.2 from ht).symm.trans hrt.symm⟩
    rw [← costNodeLanguage_eq_least]
    exact ⟨r,k,hRule,dr⟩

theorem allowed_language (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (obs w)) :
    grammarLanguage (allowedRules R obs e mul ok) (allowedInitial I ok) =
      grammarLanguage R I := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [allowed_yield R obs e mul ok hnil happend hOK] at hw
    exact ⟨A.val.1,hA,hw.1⟩
  · rintro ⟨A,hA,hw⟩
    refine ⟨⟨(A,obs w),hOK A w hw⟩,hA,?_⟩
    rw [allowed_yield R obs e mul ok hnil happend hOK]
    exact ⟨hw,rfl⟩

theorem allowed_spp (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (obs w))
    (X : N → Set (Word α)) (hX : SoundPrefixedPoint R I X) :
    SoundPrefixedPoint (allowedRules R obs e mul ok) (allowedInitial I ok)
      (fun A => X A.val.1 ∩ fiber obs A.val.2) := by
  apply (spp_iff _ _ _).mpr
  refine ⟨allowed_family_closed R obs e mul ok hnil happend X hX.1,?_⟩
  intro A hA w hw
  rw [allowed_language R I obs e mul ok hnil happend hOK]
  exact ((spp_iff R I X).mp hX).2 A.val.1 hA hw.1

end KuriyamaMathlib
