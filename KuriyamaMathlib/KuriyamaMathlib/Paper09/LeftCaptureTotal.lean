import KuriyamaMathlib.CFG.LeftCaptureBudget
import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.Paper09.TaggedFamily
import Mathlib.Tactic.Linarith

/-! lem:capture-left and thm:tagged(b), total length.  With the total
length of def:presentation (one unit per production and per kernel word on
top of the lengths), every kernel presentation has total length at least
`√(2|R|)`, in the integer form `2|R| ≤ total²`. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem left_capture_total_length [Fintype N] [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Finset (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A) : Set (Word α))))
    (Rword T T₀ : Word α) (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (hT : T ≠ [])
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (hf : (grammarLanguage R I).Finite) :
    2 * Rword.length ≤ (productionLength P + kernelLength K)^2 := by
  classical
  have hpos := kernel_length_positive R I K hK hf ⟨Rword ++ T, hc.1⟩
  have hκ : ∀ A w, w ∈ (↑(K A) : Set (Word α)) → w.length ≤ kernelLength K := by
    intro A w hw
    have h := kernel_word_charge K A w hw
    omega
  have hb := left_capture_production_budget R I (fun A => ↑(K A)) hK
    Rword T T₀ hc hT (kernelLength K) hκ P hP hf
  rw [max_eq_left hpos] at hb
  have hmul := Nat.mul_le_mul_right (kernelLength K) (production_rhs_sum_le P)
  have h : Rword.length ≤ 2 * (productionLength P * kernelLength K) := by
    have := Nat.mul_le_mul_left 2 hmul
    omega
  have hi : (Rword.length : Int) ≤ 2 * ((productionLength P : Int) * (kernelLength K : Int)) := by
    exact_mod_cast h
  have hs : 2 * (Rword.length : Int) ≤
      ((productionLength P : Int) + (kernelLength K : Int))^2 := by
    nlinarith [sq_nonneg ((productionLength P : Int) - (kernelLength K : Int))]
  exact_mod_cast hs

end KuriyamaMathlib

namespace KuriyamaMathlib.TaggedDoubling
open LeanCfgProject.TCS1
open BracketedDoubling
universe v z
variable {N : Type v} {M : Type z}

/-- Theorem 6.10(b), total length: `2(3·2^n-n-5) ≤ total²`, i.e. total
length at least `√(2(3·2^n-n-5))`. -/
theorem tagged_kernel_total_length [Fintype N]
    (R : MixedRules N TLetter) (I : Set N) (K : N → Finset (Word TLetter))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = taggedLanguage n)
    (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (↑(K A) : Set (Word TLetter))))
    (P : Finset (N × List (MixedSymbol N TLetter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2 * (3 * 2 ^ n - n - 5) ≤ (productionLength P + kernelLength K)^2 := by
  letI : Nonempty TLetter := ⟨Sum.inl BracketedDoubling.Letter.leaf⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hc : LeftCaptureCondition (grammarLanguage R I) (lift (rightPrefix (k + 1)))
      (lift (markedTail (k + 1))) (lift (cleanTail (k + 1))) := by
    rw [hL]
    exact taggedLanguage_left_capture k
  have hT : lift (markedTail (k + 1)) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [lift_length, markedTail_length] at hl
    simp at hl
  have hf : (grammarLanguage R I).Finite := by
    rw [hL]
    exact taggedLanguage_finite _
  have h := left_capture_total_length R I K hK _ _ _ hc hT P hP hf
  rw [lift_length, rightPrefix_length] at h
  simpa only [show k + 1 + 1 = k + 2 from rfl] using h

/-- Theorem 6.10(b), total length, typed under any observer. -/
theorem tagged_typed_kernel_total_length [Fintype N]
    (R : MixedRules N TLetter) (I : Set N) (K : N → Finset (Word TLetter))
    (obs : Word TLetter → M) (τ : N → M)
    (hHom : ∀ A, (↑(K A) : Set (Word TLetter)) ⊆ fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = taggedLanguage n)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(K A) : Set (Word TLetter)) obs (τ A)))
    (P : Finset (N × List (MixedSymbol N TLetter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2 * (3 * 2 ^ n - n - 5) ≤ (productionLength P + kernelLength K)^2 :=
  tagged_kernel_total_length R I K n hn hL
    ((typed_kernel_spp_iff R I obs τ (fun A => ↑(K A)) hHom hType).mp hK) P hP

end KuriyamaMathlib.TaggedDoubling
