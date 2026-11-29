import KuriyamaMathlib.Families.WeakFCPNegativeReduction
import KuriyamaMathlib.Families.WeakFCPFrameShape
import KuriyamaMathlib.Families.WeakFCPBoundedDiagonal

/-! Only the nested mirror-pumping category extraction remains
as an explicit premise of the negative proof. The frame shape and
diagonal bound are derived, rather than assumed. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

def KYMirrorCategory : Prop :=
  ∀ (N : Type) (_ : Fintype N) (R : MixedRules N Letter) (I : Set N),
    FiniteRulePresentation R → grammarLanguage R I=Lprime →
    ∃ B : N, (∃ u∈V, ∃ z∈V0, u++[dollar]++z∈LeastClosedLanguage R B) ∧
      CategoryShape (LeastClosedLanguage R B)

theorem KYCategoryWitness_of_mirror (h : KYMirrorCategory) : KYCategoryWitness := by
  intro N hN R I hf hL
  letI : Fintype N := hN
  obtain ⟨B,⟨u,hu,z,hz,hw⟩,hs⟩ := h N hN R I hf hL
  obtain ⟨F,hF⟩ := hf
  let ρ := F.sup (fun p => p.2.length)
  have hρ : ∀ A rhs, R A rhs → rhs.length≤ρ := by
    intro A rhs hr
    exact Finset.le_sup (f := fun p => p.2.length) ((hF A rhs).mpr hr)
  refine ⟨B,(max ρ 1)^(Fintype.card N),⟨_,hw,by simp⟩,hs,?_,?_⟩
  · exact dollar_yield_frame_shape _ u z hu hz hw
  · exact category_diagonal_bound R B ρ hρ hs

theorem weakFCP_not_typed_of_mirror (h : KYMirrorCategory) (k : Nat) :
    Lplus ∉ LanguageClass indicatorObservation .weakFrame k :=
  weakFCP_not_typed_of_KY (KYCategoryWitness_of_mirror h) k

end KuriyamaMathlib.WeakFCPWitness
