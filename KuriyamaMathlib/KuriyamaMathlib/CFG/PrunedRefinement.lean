import KuriyamaMathlib.CFG.AllowedRefinement

/-! Pruning of nonterminal fibres: exact yields require admissibility only
for nonterminals that can occur on a RHS. In particular initial-only
labels can be pruned according to the desired output observation. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem lift_allowed_derivation_rhs (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (J : Set N)
    (hOK : ∀ A ∈ J, ∀ w, w ∈ LeastClosedLanguage R A → ok A (obs w))
    (hR : ∀ A rhs, R A rhs → ∀ B, Sum.inl B ∈ rhs → B ∈ J)
    {rhs : List (MixedSymbol N α)} {w : Word α} {k : Nat}
    (d : CostDerives R rhs w k)
    (hJ : ∀ B, Sum.inl B ∈ rhs → B ∈ J) :
    ∃ r : List (MixedSymbol (AllowedNT ok) α), r.map allowedErase = rhs ∧
      rhsType obs (fun A => A.val.2) e mul r = obs w ∧
      CostDerives (allowedRules R obs e mul ok) r w k := by
  induction d with
  | nil => exact ⟨[],rfl,hnil.symm,CostDerives.nil⟩
  | @terminal a rhs w k d ih =>
    obtain ⟨r,hr,ht,hd⟩ := ih (fun B hB => hJ B (by simp [hB]))
    refine ⟨Sum.inr a::r,by simp [allowedErase,hr],?_,CostDerives.terminal a hd⟩
    change mul (obs [a]) (rhsType obs (fun A : AllowedNT ok => A.val.2) e mul r) =
      obs ([a]++w)
    rw [ht,happend]
  | @nonterminal A body rest x y n m hr dh dt ihHead ihTail =>
    obtain ⟨b,hb,hbt,db⟩ := ihHead (hR A body hr)
    obtain ⟨r,he,ht,dr⟩ := ihTail (fun B hB => hJ B (by simp [hB]))
    have hx : x ∈ LeastClosedLanguage R A :=
      leastClosed_closed R A ⟨body,hr,costDerives_realizes R _ (leastClosed_closed R) dh⟩
    let B : AllowedNT ok := ⟨(A,obs x),hOK A (hJ A (by simp)) x hx⟩
    have hRule : allowedRules R obs e mul ok B b :=
      ⟨by change R A (b.map allowedErase); rw [hb]; exact hr,hbt.symm⟩
    refine ⟨Sum.inl B::r,by simp [allowedErase,B,he],?_,
      CostDerives.nonterminal B hRule db dr⟩
    change mul (obs x) (rhsType obs (fun A : AllowedNT ok => A.val.2) e mul r) =
      obs (x++y)
    rw [ht,happend]


theorem allowed_yield_rhs (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    (hnil : obs [] = e) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (J : Set N)
    (hOK : ∀ A ∈ J, ∀ w, w ∈ LeastClosedLanguage R A → ok A (obs w))
    (hR : ∀ A rhs, R A rhs → ∀ B, Sum.inl B ∈ rhs → B ∈ J)
    (A : AllowedNT ok) :
    LeastClosedLanguage (allowedRules R obs e mul ok) A =
      LeastClosedLanguage R A.val.1 ∩ fiber obs A.val.2 := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (allowed_family_closed R obs e mul ok hnil happend _
      (leastClosed_closed R)) A
  · rintro w ⟨hw,ht⟩
    rw [← costNodeLanguage_eq_least] at hw
    obtain ⟨rhs,k,hr,hd⟩ := hw
    obtain ⟨r,he,hrt,dr⟩ := lift_allowed_derivation_rhs R obs e mul ok hnil happend J hOK hR hd (hR _ _ hr)
    have hRule : allowedRules R obs e mul ok A r :=
      ⟨by rw [he]; exact hr,(show obs w = A.val.2 from ht).symm.trans hrt.symm⟩
    rw [← costNodeLanguage_eq_least]
    exact ⟨r,k,hRule,dr⟩


end KuriyamaMathlib
