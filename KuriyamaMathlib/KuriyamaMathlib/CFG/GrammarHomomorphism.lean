import KuriyamaMathlib.CFG.LeastSemantics

/-! A map of nonterminal labels that preserves productions transports
least-language membership. Injectivity of the map is not necessary. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def mapMixedSymbol (f : N → M) : MixedSymbol N α → MixedSymbol M α
  | .inl A => .inl (f A)
  | .inr a => .inr a

theorem rhs_realizes_map_iff (f : N → M) (X : M → Set (Word α))
    (rhs : List (MixedSymbol N α)) (w : Word α) :
    RhsRealizes (fun A => X (f A)) rhs w ↔
      RhsRealizes X (rhs.map (mapMixedSymbol f)) w := by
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

theorem leastClosed_hom (R : MixedRules N α) (S : MixedRules M α)
    (f : N → M)
    (hf : ∀ A rhs, R A rhs → S (f A) (rhs.map (mapMixedSymbol f)))
    (A : N) : LeastClosedLanguage R A ⊆ LeastClosedLanguage S (f A) := by
  apply leastClosed_subset R
  intro B w hw
  obtain ⟨rhs,hr,hd⟩ := hw
  exact leastClosed_closed S (f B) ⟨_,hf B rhs hr,
    (rhs_realizes_map_iff f (LeastClosedLanguage S) rhs w).mp hd⟩

theorem grammarLanguage_hom (R : MixedRules N α) (S : MixedRules M α)
    (I : Set N) (J : Set M) (f : N → M)
    (hf : ∀ A rhs, R A rhs → S (f A) (rhs.map (mapMixedSymbol f)))
    (hi : ∀ A ∈ I, f A ∈ J) :
    grammarLanguage R I ⊆ grammarLanguage S J := by
  rintro w ⟨A,hA,hw⟩
  exact ⟨f A,hi A hA,leastClosed_hom R S f hf A hw⟩

end KuriyamaMathlib
