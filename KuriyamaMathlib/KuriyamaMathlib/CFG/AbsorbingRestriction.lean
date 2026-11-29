import KuriyamaMathlib.CFG.SupportRestriction

/-! Downward-closed nonterminal restriction. Unlike SupportRestriction's
global support hypothesis, excluded rule heads may have productions.
This is the restriction needed for an absorbing observer value. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem lift_downward_derivation (R : MixedRules N α) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A → ∀ B, Sum.inl B ∈ rhs → P B)
    {rhs : List (MixedSymbol N α)} {w : Word α} {n : Nat}
    (d : CostDerives R rhs w n)
    (hs : ∀ B, Sum.inl B ∈ rhs → P B) :
    ∃ s : List (MixedSymbol (SupportedNT P) α),
      s.map supportErase=rhs ∧ CostDerives (supportRules R P) s w n := by
  induction d with
  | nil => exact ⟨[],rfl,CostDerives.nil⟩
  | @terminal a rhs w n d ih =>
    obtain ⟨s,he,hd⟩ := ih (fun B h => hs B (List.mem_cons_of_mem _ h))
    exact ⟨Sum.inr a::s,by simp [supportErase,he],CostDerives.terminal a hd⟩
  | @nonterminal A body rest x y n m hr head tail ihHead ihTail =>
    have hA : P A := hs A (by simp)
    obtain ⟨b,hb,hd⟩ := ihHead (hP A body hr hA)
    obtain ⟨s,he,ht⟩ := ihTail (fun B h => hs B (List.mem_cons_of_mem _ h))
    let B : SupportedNT P := ⟨A,hA⟩
    have hB : supportRules R P B b := by
      change R A (b.map supportErase)
      rw [hb]
      exact hr
    exact ⟨Sum.inl B::s,by simp [supportErase,B,he],CostDerives.nonterminal B hB hd ht⟩

theorem downward_yield (R : MixedRules N α) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A → ∀ B, Sum.inl B ∈ rhs → P B)
    (A : SupportedNT P) :
    LeastClosedLanguage (supportRules R P) A = LeastClosedLanguage R A.val := by
  apply Set.Subset.antisymm
  · exact leastClosed_subset _ (support_family_closed R P _ (leastClosed_closed R)) A
  · intro w hw
    rw [← costNodeLanguage_eq_least] at hw
    obtain ⟨rhs,n,hr,hd⟩ := hw
    obtain ⟨s,he,hd'⟩ := lift_downward_derivation R P hP hd (hP A.val rhs hr A.property)
    rw [← costNodeLanguage_eq_least]
    refine ⟨s,n,?_,hd'⟩
    change R A.val (s.map supportErase)
    rw [he]
    exact hr

theorem downward_language (R : MixedRules N α) (I : Set N) (P : N → Prop)
    (hP : ∀ A rhs, R A rhs → P A → ∀ B, Sum.inl B ∈ rhs → P B) :
    grammarLanguage (supportRules R P) (supportInitial I P) =
      initialLanguage (I ∩ {A | P A}) (LeastClosedLanguage R) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [downward_yield R P hP] at hw
    exact ⟨A.val,⟨hA,A.property⟩,hw⟩
  · rintro ⟨A,hA,hw⟩
    let B : SupportedNT P := ⟨A,hA.2⟩
    refine ⟨B,hA.1,?_⟩
    rw [downward_yield R P hP]
    exact hw

universe z
variable {M : Type z}

theorem rhsType_absorbing_child (obs : Word α → M) (τ : N → M)
    (e bad : M) (mul : M → M → M)
    (hl : ∀ x, mul bad x=bad) (hr : ∀ x, mul x bad=bad)
    (rhs : List (MixedSymbol N α)) (B : N)
    (hb : τ B=bad) (hm : Sum.inl B ∈ rhs) :
    rhsType obs τ e mul rhs=bad := by
  induction rhs with
  | nil => simp at hm
  | cons s rhs ih =>
    rcases List.mem_cons.mp hm with he | ht
    · subst s
      simp only [rhsType,hb,hl]
    · cases s <;> simp only [rhsType,ih ht,hr]

theorem absorbing_downward (R : MixedRules N α)
    (obs : Word α → M) (τ : N → M) (e bad : M) (mul : M → M → M)
    (hl : ∀ x, mul bad x=bad) (hr : ∀ x, mul x bad=bad)
    (hτ : ∀ A rhs, R A rhs → τ A=rhsType obs τ e mul rhs) :
    ∀ A rhs, R A rhs → τ A ≠ bad → ∀ B, Sum.inl B ∈ rhs → τ B ≠ bad := by
  intro A rhs hR hA B hB he
  exact hA ((hτ A rhs hR).trans (rhsType_absorbing_child obs τ e bad mul hl hr rhs B he hB))

theorem absorbing_language (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (e bad : M) (mul : M → M → M)
    (hl : ∀ x, mul bad x=bad) (hr : ∀ x, mul x bad=bad)
    (hτ : ∀ A rhs, R A rhs → τ A=rhsType obs τ e mul rhs)
    (ht : RuleFiberConsistent R obs τ) :
    grammarLanguage (supportRules R (fun A => τ A ≠ bad))
      (supportInitial I (fun A => τ A ≠ bad)) =
      grammarLanguage R I ∩ {w | obs w ≠ bad} := by
  rw [downward_language R I _ (absorbing_downward R obs τ e bad mul hl hr hτ)]
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    have he : obs w=τ A := leastClosed_typed R obs τ ht A hw
    exact ⟨⟨A,hA.1,hw⟩,fun h => hA.2 (he.symm.trans h)⟩
  · rintro ⟨⟨A,hA,hw⟩,hb⟩
    have he : obs w=τ A := leastClosed_typed R obs τ ht A hw
    exact ⟨A,⟨hA,fun h => hb (he.trans h)⟩,hw⟩

end KuriyamaMathlib
