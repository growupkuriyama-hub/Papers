import KuriyamaMathlib.CFG.ProductionBudget
import KuriyamaMathlib.Paper09.DeletionLowerBound
import Mathlib.Tactic.Linarith

/-! Exact integer form of the total-length lower bound in 09.
The definition counts one unit per production and per kernel word,
including an empty word, as in def:presentation. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def productionLength (P : Finset (N × List (MixedSymbol N α))) : Nat :=
  ∑ p ∈ P, (p.2.length + 1)

def kernelLength [Fintype N] (K : N → Finset (Word α)) : Nat :=
  ∑ A : N, ∑ w ∈ K A, (w.length + 1)

theorem production_rhs_sum_le (P : Finset (N × List (MixedSymbol N α))) :
    (∑ p ∈ P, p.2.length) ≤ productionLength P := by
  unfold productionLength
  exact Finset.sum_le_sum (fun _ _ => Nat.le_succ _)

theorem kernel_word_charge [Fintype N] (K : N → Finset (Word α))
    (A : N) (w : Word α) (hw : w ∈ K A) :
    w.length + 1 ≤ kernelLength K := by
  classical
  have h₁ : w.length + 1 ≤ ∑ e ∈ K A, (e.length + 1) :=
    Finset.single_le_sum (f := fun e => e.length+1) (fun _ _ => Nat.zero_le _) hw
  have h₂ : (∑ e ∈ K A, (e.length+1)) ≤ kernelLength K := by
    unfold kernelLength
    exact Finset.single_le_sum (f := fun B => ∑ e ∈ K B, (e.length+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
  exact h₁.trans h₂

theorem finite_empty_closure [Nonempty α] (L : Set (Word α)) (hf : L.Finite) :
    closure L ∅ = ∅ := by
  classical
  obtain ⟨B,hB⟩ := finite_language_length_bound L hf
  let a : α := Classical.choice inferInstance
  apply Set.Subset.antisymm
  · intro w hw
    have hc : (List.replicate (B+1) a, []) ∈ frames L ∅ := by
      intro x hx
      exact False.elim hx
    have hm := hw _ hc
    have h := hB _ hm
    simp [List.length_append] at h
    omega
  · exact Set.empty_subset _

theorem kernel_length_positive [Fintype N] [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Finset (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A) : Set (Word α))))
    (hf : (grammarLanguage R I).Finite) (hne : (grammarLanguage R I).Nonempty) :
    1 ≤ kernelLength K := by
  classical
  obtain ⟨w,A,hA,hw⟩ := hne
  have hx := leastClosed_subset R hK.1 A hw
  by_contra h
  have hempty : K A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hc := kernel_word_charge K A e he
    omega
  rw [hempty,Finset.coe_empty,finite_empty_closure _ hf] at hx
  exact hx

theorem general_kernel_total_length [Fintype N] [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Finset (Word α))
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A) : Set (Word α))))
    (Rword T T₀ : Word α) (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (hf : (grammarLanguage R I).Finite) :
    4 * Rword.length ≤ (productionLength P + kernelLength K)^2 := by
  classical
  have hpos := kernel_length_positive R I K hK hf ⟨Rword ++ T,((hc Rword).mpr rfl).1⟩
  have hκ : ∀ A w, w ∈ (↑(K A) : Set (Word α)) → w.length ≤ kernelLength K := by
    intro A w hw
    have h := kernel_word_charge K A w hw
    omega
  have hb := general_kernel_production_budget R I (fun A => ↑(K A)) hK
    Rword T T₀ hc (kernelLength K) hκ P hP hf
  rw [max_eq_left hpos] at hb
  have hmul := Nat.mul_le_mul_right (kernelLength K) (production_rhs_sum_le P)
  have h := hb.trans hmul
  have hi : (Rword.length : Int) ≤ (productionLength P : Int) * (kernelLength K : Int) := by
    exact_mod_cast h
  have hs : 4 * (Rword.length : Int) ≤ ((productionLength P : Int) + (kernelLength K : Int))^2 := by
    nlinarith [sq_nonneg ((productionLength P : Int) - (kernelLength K : Int))]
  exact_mod_cast hs

theorem deleted_kernel_total_length [Fintype N]
    (R : MixedRules N BracketedDoubling.Letter) (I : Set N)
    (K : N → Finset (Word BracketedDoubling.Letter))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = BracketedDoubling.deletedLanguage n)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (↑(K A) : Set (Word BracketedDoubling.Letter))))
    (P : Finset (N × List (MixedSymbol N BracketedDoubling.Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    4*(3*2^n-n-5) ≤ (productionLength P + kernelLength K)^2 := by
  classical
  letI : Nonempty BracketedDoubling.Letter := ⟨BracketedDoubling.Letter.leaf⟩
  cases n with
  | zero => omega
  | succ k =>
    have hc : CaptureCondition (grammarLanguage R I)
        (BracketedDoubling.rightPrefix k) (BracketedDoubling.markedTail k)
        (BracketedDoubling.cleanTail k) := by
      rw [hL]
      exact BracketedDoubling.rightmost_capture k
    have hf : (grammarLanguage R I).Finite := by
      rw [hL]
      exact BracketedDoubling.deletedLanguage_finite _
    have h := general_kernel_total_length R I K hK _ _ _ hc P hP hf
    rw [BracketedDoubling.rightPrefix_length] at h
    exact h

theorem deleted_typed_kernel_total_length [Fintype N]
    (R : MixedRules N BracketedDoubling.Letter) (I : Set N)
    (K : N → Finset (Word BracketedDoubling.Letter))
    (obs : Word BracketedDoubling.Letter → M) (τ : N → M)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, (↑(K A) : Set (Word BracketedDoubling.Letter)) ⊆ fiber obs (τ A))
    (n : Nat) (hn : 2 ≤ n)
    (hL : grammarLanguage R I = BracketedDoubling.deletedLanguage n)
    (hK : SoundPrefixedPoint R I (fun A => typedClosure (grammarLanguage R I) (↑(K A)) obs (τ A)))
    (P : Finset (N × List (MixedSymbol N BracketedDoubling.Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    4*(3*2^n-n-5) ≤ (productionLength P + kernelLength K)^2 :=
  deleted_kernel_total_length R I K n hn hL
    ((typed_kernel_spp_iff R I obs τ (fun A => ↑(K A)) hHom hTyped).mp hK) P hP

end KuriyamaMathlib
