import KuriyamaMathlib.Learning.SampleFactors
import KuriyamaMathlib.Paper09.DeletionLowerBound

/-! Primal candidate counting. Nonempty kernels of at most k factors
are represented by padded k-tuples. A homogeneous kernel determines
its observation value, so typed labels incur no additional type factor. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z} [DecidableEq α]

theorem small_kernel_labels_card [Fintype N] (E : Finset (Word α))
    (K : N → Finset (Word α)) (k : Nat)
    (hsub : ∀ A, K A ⊆ E) (hne : ∀ A, (K A).Nonempty)
    (hcard : ∀ A, (K A).card ≤ k) (hinj : Function.Injective K) :
    Fintype.card N ≤ E.card^k := by
  classical
  have hex : ∀ A : N, ∃ f : Fin k → {x // x ∈ E},
      (Finset.univ.image (fun i => (f i).val))=K A := by
    intro A
    let e := Fintype.equivFin {x // x ∈ K A}
    obtain ⟨x,hx⟩ := hne A
    let base : {x // x ∈ K A} := ⟨x,hx⟩
    let g : Fin k → {x // x ∈ K A} := fun i =>
      if h : i.val < Fintype.card {x // x ∈ K A} then e.symm ⟨i.val,h⟩ else base
    let f : Fin k → {x // x ∈ E} := fun i => ⟨(g i).val,hsub A (g i).property⟩
    refine ⟨f,?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hw
      exact he ▸ (g i).property
    · intro hw
      let y : {x // x ∈ K A} := ⟨w,hw⟩
      let j := e y
      have hj : j.val < k := by
        have h : Fintype.card {x // x ∈ K A} ≤ k := by simpa only [Fintype.card_coe] using hcard A
        exact j.isLt.trans_le h
      let i : Fin k := ⟨j.val,hj⟩
      have hi : i.val < Fintype.card {x // x ∈ K A} := j.isLt
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change (g i).val=w
      unfold g
      rw [dif_pos hi]
      have heq : (⟨i.val,hi⟩ : Fin (Fintype.card {x // x ∈ K A})) = j := rfl
      rw [heq,Equiv.symm_apply_apply]
  choose f hf using hex
  have hi : Function.Injective f := by
    intro A B he
    apply hinj
    rw [← hf A,← hf B,he]
  have h := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using h

theorem homogeneous_kernel_injective (K : N → Finset (Word α))
    (obs : Word α → M) (τ : N → M)
    (hne : ∀ A, (K A).Nonempty)
    (hHom : ∀ A, (↑(K A) : Set (Word α)) ⊆ fiber obs (τ A))
    (hlabel : Function.Injective (fun A => (K A,τ A))) :
    Function.Injective K := by
  intro A B he
  obtain ⟨w,hw⟩ := hne A
  have ha : obs w=τ A := hHom A hw
  have hb : obs w=τ B := hHom B (he ▸ hw)
  apply hlabel
  exact Prod.ext he (ha.symm.trans hb)

theorem allSampleFactor_length (D : Finset (Word α)) (w : Word α)
    (hw : w ∈ allSampleFactors D) : w.length ≤ sampleSize D := by
  rcases Finset.mem_insert.mp hw with rfl | hw
  · simp
  · exact sampleFactor_length D w hw

namespace BracketedDoubling

/-- This theorem concerns the candidate shape and the limit SPP,
not yet the implementation or convergence of KY2017 Algorithm 2. -/
theorem primal_data_lower_bound [Fintype N] (D : Finset (Word Letter))
    (R : MixedRules N Letter) (I : Set N) (K : N → Finset (Word Letter))
    (obs : Word Letter → M) (τ : N → M)
    (n r k : Nat) (hn : 2 ≤ n) (hD : 2 ≤ sampleSize D)
    (hL : grammarLanguage R I = deletedLanguage n)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, (↑(K A) : Set (Word Letter)) ⊆ fiber obs (τ A))
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(K A)) obs (τ A)))
    (hsub : ∀ A, K A ⊆ allSampleFactors D)
    (hne : ∀ A, (K A).Nonempty) (hcard : ∀ A, (K A).card ≤ k)
    (hlabel : Function.Injective (fun A => (K A,τ A)))
    (hR : ∀ A rhs, R A rhs → rhs.length ≤ (r+1)*sampleSize D+r) :
    3*2^n-n-5 ≤ (2*r+1)*(sampleSize D)^(2*k+2) := by
  let d := sampleSize D
  have hd : 1 ≤ d := by omega
  have hN := small_kernel_labels_card (allSampleFactors D) K k hsub hne hcard
    (homogeneous_kernel_injective K obs τ hne hHom hlabel)
  have hE := allSampleFactors_card D hD
  have hcardN : Fintype.card N ≤ d^(2*k) := by
    rw [pow_mul]
    exact hN.trans (Nat.pow_le_pow_left hE k)
  have hρ : ∀ A rhs, R A rhs → rhs.length ≤ (2*r+1)*d := by
    intro A rhs hr
    have h := hR A rhs hr
    have hh : r ≤ r*d := by simpa using Nat.mul_le_mul_left r hd
    change rhs.length ≤ (2*r+1)*d
    calc
      rhs.length ≤ (r+1)*d+r := h
      _ ≤ (r+1)*d+r*d := Nat.add_le_add_left hh _
      _ = (2*r+1)*d := by ring
  have hb := deleted_typed_kernel_lower_bound R I (fun A => ↑(K A))
    obs τ hTyped hHom n hn hL hK ((2*r+1)*d) d hρ
    (fun A w hw => allSampleFactor_length D w (hsub A hw))
  rw [max_eq_left hd] at hb
  calc
    3*2^n-n-5 ≤ (2*r+1)*d*Fintype.card N*d := hb
    _ ≤ (2*r+1)*d*d^(2*k)*d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hcardN)
    _ = (2*r+1)*d^(2*k+2) := by
      rw [pow_add]
      ring

end BracketedDoubling
end KuriyamaMathlib
