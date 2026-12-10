import KuriyamaMathlib.CFG.CostDerivation

/-! Restrict a grammar over an ambient label type to a subtype
containing every rule head and initial label. Successful derivations
cannot expand an excluded label. This bridge is independent of
observations and useful for finite candidate grammars. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

abbrev SupportedNT (P : N → Prop) := {A : N // P A}

def supportErase {P : N → Prop} :
    MixedSymbol (SupportedNT P) α → MixedSymbol N α
  | .inl A => .inl A.val
  | .inr a => .inr a

def supportRules (R : MixedRules N α) (P : N → Prop) :
    MixedRules (SupportedNT P) α :=
  fun A rhs => R A.val (rhs.map supportErase)

def supportInitial (I : Set N) (P : N → Prop) : Set (SupportedNT P) :=
  {A | A.val ∈ I}

theorem support_erase_realizes {P : N → Prop} (X : N → Set (Word α))
    (rhs : List (MixedSymbol (SupportedNT P) α)) (w : Word α) :
    RhsRealizes (fun A : SupportedNT P => X A.val) rhs w ↔
      RhsRealizes X (rhs.map supportErase) w := by
  induction rhs generalizing w with
  | nil => rfl
  | cons s rhs ih =>
    cases s with
    | inl A =>
      constructor
      · rintro ⟨x,y,h,hx,hy⟩
        exact ⟨x,y,h,hx,(ih y).mp hy⟩
      · rintro ⟨x,y,h,hx,hy⟩
        exact ⟨x,y,h,hx,(ih y).mpr hy⟩
    | inr a =>
      constructor
      · rintro ⟨y,h,hy⟩
        exact ⟨y,h,(ih y).mp hy⟩
      · rintro ⟨y,h,hy⟩
        exact ⟨y,h,(ih y).mpr hy⟩

theorem support_family_closed (R : MixedRules N α) (P : N → Prop)
    (X : N → Set (Word α)) (hX : GrammarClosed R X) :
    GrammarClosed (supportRules R P) (fun A => X A.val) := by
  intro A w hw
  obtain ⟨rhs,hr,hy⟩ := hw
  exact hX A.val ⟨rhs.map supportErase,hr,(support_erase_realizes X rhs w).mp hy⟩

theorem lift_supported_derivation (R : MixedRules N α) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n) :
    ∃ s : List (MixedSymbol (SupportedNT P) α),
      s.map supportErase=rhs ∧ CostDerives (supportRules R P) s w n := by
  induction d with
  | nil => exact ⟨[],rfl,CostDerives.nil⟩
  | @terminal a rhs w n d ih =>
    obtain ⟨s,hs,hd⟩ := ih
    exact ⟨Sum.inr a::s,by simp [supportErase,hs],CostDerives.terminal a hd⟩
  | @nonterminal A body rest x y n m hr head tail ihHead ihTail =>
    obtain ⟨b,hb,hd⟩ := ihHead
    obtain ⟨s,hs,ht⟩ := ihTail
    let B : SupportedNT P := ⟨A,hP A body hr⟩
    have hB : supportRules R P B b := by
      change R A (b.map supportErase)
      rw [hb]
      exact hr
    exact ⟨Sum.inl B::s,by simp [supportErase,B,hs],CostDerives.nonterminal B hB hd ht⟩

theorem support_yield (R : MixedRules N α) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A) (A : SupportedNT P) :
    LeastClosedLanguage (supportRules R P) A = LeastClosedLanguage R A.val := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (support_family_closed R P _ (leastClosed_closed R)) A
  · intro w hw
    rw [← costNodeLanguage_eq_least] at hw
    obtain ⟨rhs,n,hr,hd⟩ := hw
    obtain ⟨s,hs,hd'⟩ := lift_supported_derivation R P hP hd
    rw [← costNodeLanguage_eq_least]
    refine ⟨s,n,?_,hd'⟩
    change R A.val (s.map supportErase)
    rw [hs]
    exact hr

theorem support_language (R : MixedRules N α) (I : Set N) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A) (hI : ∀ A ∈ I, P A) :
    grammarLanguage (supportRules R P) (supportInitial I P)=grammarLanguage R I := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [support_yield R P hP] at hw
    exact ⟨A.val,hA,hw⟩
  · rintro ⟨A,hA,hw⟩
    let B : SupportedNT P := ⟨A,hI A hA⟩
    refine ⟨B,hA,?_⟩
    rw [support_yield R P hP]
    exact hw

theorem support_spp (R : MixedRules N α) (I : Set N) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A) (hI : ∀ A ∈ I, P A)
    (X : N → Set (Word α)) (hX : SoundPrefixedPoint R I X) :
    SoundPrefixedPoint (supportRules R P) (supportInitial I P) (fun A => X A.val) := by
  apply (spp_iff _ _ _).mpr
  refine ⟨support_family_closed R P X hX.1,?_⟩
  intro A hA
  rw [support_language R I P hP hI]
  exact ((spp_iff R I X).mp hX).2 A.val hA

end KuriyamaMathlib
