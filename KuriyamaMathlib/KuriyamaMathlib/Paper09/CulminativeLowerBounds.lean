import KuriyamaMathlib.Families.CulminativeMark
import KuriyamaMathlib.CFG.MinimumWordBounds

namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
universe v z
variable {N : Type v} {M : Type z}

theorem oneMarkLanguage_finite (n : Nat) : (oneMarkLanguage n).Finite :=
  (fullLanguage_finite n).subset (fun w hw => ((oneMarkLanguage_iff n w).mp hw).1)

theorem oneMark_kernel_lower (R : MixedRules N Letter) (I : Set N)
    (K : N → Set (Word Letter)) (n κ : Nat)
    (hL : grammarLanguage R I=oneMarkLanguage (n+1))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (hκ : ∀ A w, w∈K A → w.length≤κ) :
    3*2^n≤κ := by
  letI : Nonempty Letter := ⟨Letter.leaf⟩
  apply finite_language_kernel_minimum R I K hK
    (by rw [hL]; exact oneMarkLanguage_finite _) 
    (by rw [hL]; obtain ⟨w,hw,_⟩ := oneMarkLanguage_minimum n; exact ⟨w,hw⟩)
    (3*2^n) κ
  · intro w hw
    rw [hL] at hw
    exact oneMarkLanguage_length_lower n w hw
  · exact hκ

theorem oneMark_typed_kernel_lower (R : MixedRules N Letter) (I : Set N)
    (K : N → Set (Word Letter)) (obs : Word Letter → M) (τ : N → M)
    (n κ : Nat) (hL : grammarLanguage R I=oneMarkLanguage (n+1))
    (hType : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, K A⊆fiber obs (τ A))
    (hK : SoundPrefixedPoint R I (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (hκ : ∀ A w, w∈K A → w.length≤κ) :
    3*2^n≤κ :=
  oneMark_kernel_lower R I K n κ hL
    ((typed_kernel_spp_iff R I obs τ K hHom hType).mp hK) hκ

theorem oneMark_typed_frame_lower (R : MixedRules N Letter) (I : Set N)
    (C : N → Set (Context Letter)) (obs : Word Letter → M) (τ : N → M)
    (n ρ ell : Nat) (hL : grammarLanguage R I=oneMarkLanguage (n+1))
    (hC : SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (hinfinite : ∀ A w, w∈fiber obs (τ A) → w≠[] → ¬ (fiber obs (τ A)).Finite)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hell : ∀ A c, c∈C A → c.1.length+c.2.length≤ell) :
    3*2^n≤ρ+ell := by
  apply finite_language_frame_minimum R I C obs τ hC
    (by rw [hL]; exact oneMarkLanguage_finite _) ?_ hinfinite
    (3*2^n) ρ ell ?_ hρ hell
  · rw [hL]
    obtain ⟨w,hw,hlen⟩ := oneMarkLanguage_minimum n
    refine ⟨w,hw,?_⟩
    intro he
    rw [he] at hlen
    have hp : 0<2^n := by positivity
    simp at hlen
  · intro w hw
    rw [hL] at hw
    exact oneMarkLanguage_length_lower n w hw


theorem oneMark_untyped_frame_lower (R : MixedRules N Letter) (I : Set N)
    (C : N → Set (Context Letter)) (n ρ ell : Nat)
    (hL : grammarLanguage R I=oneMarkLanguage (n+1))
    (hC : SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I) (C A)))
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hell : ∀ A c, c∈C A → c.1.length+c.2.length≤ell) :
    3*2^n≤ρ+ell := by
  apply oneMark_typed_frame_lower R I C (fun _ => ()) (fun _ => ()) n ρ ell hL ?_ ?_ hρ hell
  · have he : (fun A => exemplars (grammarLanguage R I) (C A) ∩
          fiber (fun _ : Word Letter => ()) ()) =
        (fun A => exemplars (grammarLanguage R I) (C A)) := by
      funext A
      ext w
      simp [fiber]
    rw [he]
    exact hC
  · intro A w hw hne hf
    obtain ⟨B,hB⟩ := finite_language_length_bound _ hf
    have hm : List.replicate (B+1) Letter.leaf ∈ fiber (fun _ : Word Letter => ()) () := rfl
    have h := hB _ hm
    simp at h

end KuriyamaMathlib.BracketedDoubling
