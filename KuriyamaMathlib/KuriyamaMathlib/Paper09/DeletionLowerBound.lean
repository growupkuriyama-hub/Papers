import KuriyamaMathlib.CFG.GeneralKernelLowerBound
import KuriyamaMathlib.Families.RightmostReplacement

/-! Paper 09 thm:deletion. The target is the exact five-letter indexed
tree language with its unique clean serialization removed. Connecting
this tree definition to the named grammar G_n is a separate audit item. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
universe v z
variable {N : Type v} {M : Type z}

theorem deleted_kernel_lower_bound [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = deletedLanguage n)
    (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (ρ κ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ) :
    3 * 2 ^ n - n - 5 ≤ ρ * Fintype.card N * max κ 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hc : CaptureCondition (grammarLanguage R I)
        (rightPrefix k) (markedTail k) (cleanTail k) := by
      rw [hL]
      exact rightmost_capture k
    have hf : (grammarLanguage R I).Finite := by
      rw [hL]
      exact deletedLanguage_finite _
    have hb := general_kernel_lower_bound R I K hK
      (rightPrefix k) (markedTail k) (cleanTail k) hc κ ρ hκ hρ hf
    rw [rightPrefix_length] at hb
    exact hb

theorem deleted_typed_kernel_lower_bound [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (obs : Word Letter → M) (τ : N → M)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = deletedLanguage n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (ρ κ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ) :
    3 * 2 ^ n - n - 5 ≤ ρ * Fintype.card N * max κ 1 :=
  deleted_kernel_lower_bound R I K n hn hL
    ((typed_kernel_spp_iff R I obs τ K hHom hTyped).mp hK) ρ κ hρ hκ

end KuriyamaMathlib.BracketedDoubling
