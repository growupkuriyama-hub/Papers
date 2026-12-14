import KuriyamaMathlib.CFG.CostDerivation

/-! Product refinement for an arbitrary multiplicative word observation.
Using all pairs, rather than pruning inconsistent pairs, gives the same
language. Under a coarser typing the inconsistent pairs have empty yields.
The exact pruned construction is available via the admissible subtype
in a subsequent layer. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def eraseType : MixedSymbol (N × M) α → MixedSymbol N α
  | .inl A => .inl A.1
  | .inr a => .inr a

def productRules (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) : MixedRules (N × M) α :=
  fun A rhs => R A.1 (rhs.map eraseType) ∧
    A.2 = rhsType obs Prod.snd e mul rhs

def productInitial (I : Set N) : Set (N × M) := {A | A.1 ∈ I}

theorem productRules_typed (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (hnil : obs [] = e)
    (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y)) :
    RuleFiberConsistent (productRules R obs e mul) obs Prod.snd :=
  ruleFiberConsistent_of_types _ obs Prod.snd e mul hnil happend
    (fun _ _ hr => hr.2)

theorem rhs_erase_realizes (X : N → Set (Word α)) (Y : N × M → Set (Word α))
    (hXY : ∀ A, Y A ⊆ X A.1) (rhs : List (MixedSymbol (N × M) α))
    (w : Word α) (hw : RhsRealizes Y rhs w) :
    RhsRealizes X (rhs.map eraseType) w := by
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

theorem product_family_closed (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (hnil : obs [] = e)
    (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (X : N → Set (Word α)) (hX : GrammarClosed R X) :
    GrammarClosed (productRules R obs e mul)
      (fun A => X A.1 ∩ fiber obs A.2) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  refine ⟨?_,?_⟩
  · exact hX A.1 ⟨rhs.map eraseType,hr.1,
      rhs_erase_realizes X _ (fun _ _ hx => hx.1) rhs w hw⟩
  · exact productRules_typed R obs e mul hnil happend _
      (fun _ _ hx => hx.2) A rhs hr hw

theorem lift_cost_derivation (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (hnil : obs [] = e)
    (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    {rhs : List (MixedSymbol N α)} {w : Word α} {k : Nat}
    (d : CostDerives R rhs w k) :
    ∃ r : List (MixedSymbol (N × M) α), r.map eraseType = rhs ∧
      rhsType obs Prod.snd e mul r = obs w ∧
      CostDerives (productRules R obs e mul) r w k := by
  induction d with
  | nil => exact ⟨[],rfl,hnil.symm,CostDerives.nil⟩
  | @terminal a rhs w k d ih =>
    obtain ⟨r,hr,ht,hd⟩ := ih
    refine ⟨Sum.inr a::r,by simp [eraseType,hr],?_,CostDerives.terminal a hd⟩
    change mul (obs [a]) (rhsType obs Prod.snd e mul r) = obs ([a]++w)
    rw [ht,happend]
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    obtain ⟨b,hb,hbt,db⟩ := ihHead
    obtain ⟨r,he,ht,dr⟩ := ihTail
    have hRule : productRules R obs e mul (A,obs x) b := by
      exact ⟨by rw [hb]; exact hr,hbt.symm⟩
    refine ⟨Sum.inl (A,obs x)::r,by simp [eraseType,he],?_,
      CostDerives.nonterminal (A,obs x) hRule db dr⟩
    change mul (obs x) (rhsType obs Prod.snd e mul r) = obs (x++y)
    rw [ht,happend]

theorem product_yield (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (hnil : obs [] = e)
    (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y)) (A : N × M) :
    LeastClosedLanguage (productRules R obs e mul) A =
      LeastClosedLanguage R A.1 ∩ fiber obs A.2 := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (product_family_closed R obs e mul hnil happend _
      (leastClosed_closed R)) A
  · rintro w ⟨hw,ht⟩
    rw [← costNodeLanguage_eq_least] at hw
    obtain ⟨rhs,k,hr,hd⟩ := hw
    obtain ⟨r,he,hrt,dr⟩ := lift_cost_derivation R obs e mul hnil happend hd
    have hRule : productRules R obs e mul A r :=
      ⟨by rw [he]; exact hr, (show obs w = A.2 from ht).symm.trans hrt.symm⟩
    rw [← costNodeLanguage_eq_least]
    exact ⟨r,k,hRule,dr⟩

theorem product_language (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y)) :
    grammarLanguage (productRules R obs e mul) (productInitial (M := M) I) =
      grammarLanguage R I := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [product_yield R obs e mul hnil happend] at hw
    exact ⟨A.1,hA,hw.1⟩
  · rintro ⟨A,hA,hw⟩
    refine ⟨(A,obs w),hA,?_⟩
    rw [product_yield R obs e mul hnil happend]
    exact ⟨hw,rfl⟩

theorem product_spp (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (X : N → Set (Word α)) (hX : SoundPrefixedPoint R I X) :
    SoundPrefixedPoint (productRules R obs e mul) (productInitial (M := M) I)
      (fun A => X A.1 ∩ fiber obs A.2) := by
  apply (spp_iff _ _ _).mpr
  refine ⟨product_family_closed R obs e mul hnil happend X hX.1,?_⟩
  intro A hA w hw
  rw [product_language R I obs e mul hnil happend]
  exact ((spp_iff R I X).mp hX).2 A.1 hA hw.1

end KuriyamaMathlib
