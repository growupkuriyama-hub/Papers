import KuriyamaMathlib.Families.WeakFCPCategoryCore
import KuriyamaMathlib.Families.WeakFCPImbalance

/-! Final assembly of the negative weak-FCP theorem. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem ky_mirror_category : KYMirrorCategory := by
  intro N hN R I hf hL
  letI : Fintype N := hN
  obtain ⟨F,hF⟩ := hf
  let ρ := F.sup (fun p => p.2.length)
  have hρ : ∀ A rhs, R A rhs → rhs.length≤ρ := by
    intro A rhs hr
    exact Finset.le_sup (f := fun p => p.2.length) ((hF A rhs).mpr hr)
  exact category_shape_of_imbalance R I hL
    (ky_imbalance_of_loops R I (ky_loop_witness R I hL ρ hρ))

theorem weakFCP_not_typed (k : Nat) :
    Lplus ∉ LanguageClass indicatorObservation .weakFrame k :=
  weakFCP_not_typed_of_mirror ky_mirror_category k

end KuriyamaMathlib.WeakFCPWitness
