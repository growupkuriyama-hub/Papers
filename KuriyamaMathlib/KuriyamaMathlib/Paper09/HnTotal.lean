import KuriyamaMathlib.Paper09.TaggedTotal
import KuriyamaMathlib.Paper09.MarkedKernelUpperBound

/-! Paper 09 rem:Hn-total and cor:capture-total (typed form).

rem:Hn-total: the kernel presentation of `H_n` of prop:deletion-upper(c)
(productions `markProductions`, kernels `{markKernelWord A}`) has total
length exactly `3·2^n + n² + 30n - 25`; its kernel words contribute
`3·2^n + n² + 2n - 3` (`n = k+1`; both stated without subtraction).

cor:capture-total: the untyped statement is `general_kernel_total_length`;
the typed statement follows by the kernel reduction. -/
namespace KuriyamaMathlib.TaggedDoubling
open LeanCfgProject.TCS1
open BracketedDoubling
open scoped BigOperators

theorem pow_two_sum (n : Nat) : ∑ j : Fin n, 2 ^ (j : Nat) + 1 = 2 ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

theorem markKernel_term (k : Nat) (j : Fin (k + 1)) :
    ∑ b : Bool, ((markKernelWord ((j, b) : MarkNT (k + 1))).length + 1) =
      2 * (j : Nat) + 3 + 3 * 2 ^ (j : Nat) := by
  rw [Fintype.sum_bool]
  have h₁ := cleanWord_length_add_two (j : Nat)
  have h₂ := unaryWord_length ((j : Nat) + 1)
  simp only [markKernelWord, markLevel, if_true, Bool.false_eq_true, if_false, ite_true,
    ite_false] at *
  omega

/-- rem:Hn-total, kernel part: `3·2^n + n² + 2n - 3`. -/
theorem markKernel_length (k : Nat) :
    kernelLength (fun A : MarkNT (k + 1) => ({markKernelWord A} : Finset (Word BracketedDoubling.Letter))) + 3 =
      3 * 2 ^ (k + 1) + (k + 1) * k + 3 * (k + 1) := by
  unfold kernelLength
  simp only [Finset.sum_singleton]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun j _ => markKernel_term k j),
    Finset.sum_add_distrib, fin_sum_two_mul_add, ← Finset.mul_sum]
  have h := pow_two_sum (k + 1)
  omega

/-- rem:Hn-total: total length `3·2^n + n² + 30n - 25`. -/
theorem markedGrammar_kernel_total_length (k : Nat) :
    productionLength (markProductions k) +
      kernelLength (fun A : MarkNT (k + 1) => ({markKernelWord A} : Finset (Word BracketedDoubling.Letter))) + 25 =
      3 * 2 ^ (k + 1) + (k + 1) ^ 2 + 30 * (k + 1) := by
  have h₁ := markProductions_length k
  have h₂ := markKernel_length k
  have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
  omega

/-- The kernels of the total-length count are those of the formalized SPP of
`H_n` (prop:deletion-upper(c)). -/
theorem markKernel_finset_eq (k : Nat) (A : MarkNT (k + 1)) :
    ((({markKernelWord A} : Finset (Word BracketedDoubling.Letter))) : Set (Word BracketedDoubling.Letter)) =
      markKernel A := by
  simp [markKernel]

end KuriyamaMathlib.TaggedDoubling

namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

/-- cor:capture-total for typed kernel presentations under any observer. -/
theorem general_typed_kernel_total_length [Fintype N] [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Finset (Word α))
    (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, (↑(K A) : Set (Word α)) ⊆ fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(K A) : Set (Word α)) obs (τ A)))
    (Rword T T₀ : Word α) (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (hf : (grammarLanguage R I).Finite) :
    4 * Rword.length ≤ (productionLength P + kernelLength K)^2 :=
  general_kernel_total_length R I K
    ((typed_kernel_spp_iff R I obs τ (fun A => ↑(K A)) hHom hType).mp hK) Rword T T₀ hc P hP hf

end KuriyamaMathlib
