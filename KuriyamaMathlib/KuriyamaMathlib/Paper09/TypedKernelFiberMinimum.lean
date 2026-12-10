import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.Paper09.MarkedPresentation

/-! The first half of manuscript rem:Ln-sU. Every represented type
must have an initial kernel word of that type in the target. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem typed_initial_kernel_witness [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (hf : (grammarLanguage R I).Finite)
    (μ : M) (hμ : (grammarLanguage R I ∩ fiber obs μ).Nonempty) :
    ∃ A ∈ I, τ A = μ ∧ ∃ e ∈ K A, e ∈ grammarLanguage R I ∩ fiber obs μ := by
  obtain ⟨w,hw,hwμ⟩ := hμ
  obtain ⟨A,hA,hgen⟩ := hw
  have hx := leastClosed_subset R hK.1 A hgen
  have heq : τ A = μ := hx.2.symm.trans hwμ
  have hne : (K A).Nonempty := by
    by_contra hn
    have he : K A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hc := hx.1
    rw [he,finite_empty_closure _ hf] at hc
    exact hc
  obtain ⟨e,he⟩ := hne
  have heX : e ∈ typedClosure (grammarLanguage R I) (K A) obs (τ A) :=
    ⟨subset_closure _ _ he,hHom A he⟩
  refine ⟨A,hA,heq,e,he, ((spp_iff R I _).mp hK).2 A hA heX,?_⟩
  exact (hHom A he).trans heq

theorem typed_initial_kernel_length [Nonempty α]
    (R : MixedRules N α) (I : Set N) (K : N → Set (Word α))
    (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (hf : (grammarLanguage R I).Finite)
    (μ : M) (hμ : (grammarLanguage R I ∩ fiber obs μ).Nonempty)
    (m κ : Nat)
    (hmin : ∀ w ∈ grammarLanguage R I ∩ fiber obs μ, m ≤ w.length)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ) : m ≤ κ := by
  obtain ⟨A,_,_,e,he,heL⟩ :=
    typed_initial_kernel_witness R I K obs τ hHom hK hf μ hμ
  exact (hmin e heL).trans (hκ A e he)

namespace BracketedDoubling

theorem clean_markTyping_fiber (n : Nat) :
    fullLanguage n ∩ fiber markTyping.eval (some MarkValue.plain) = {cleanWord n} := by
  have h := markTyping_fiber false
  change fiber markTyping.eval (some MarkValue.plain) = fiber markObs (some false) at h
  rw [h,unmarked_fiber]

theorem clean_word_forced_in_typed_initial_kernel
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (τ : N → Option MarkValue)
    (n : Nat) (hL : grammarLanguage R I = fullLanguage n)
    (hf : (grammarLanguage R I).Finite)
    (hHom : ∀ A, K A ⊆ fiber markTyping.eval (τ A))
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) markTyping.eval (τ A))) :
    ∃ A ∈ I, τ A = some MarkValue.plain ∧ cleanWord n ∈ K A := by
  letI : Nonempty Letter := ⟨Letter.leaf⟩
  have hsingle : grammarLanguage R I ∩ fiber markTyping.eval (some MarkValue.plain) =
      {cleanWord n} := by rw [hL,clean_markTyping_fiber]
  have hne : (grammarLanguage R I ∩ fiber markTyping.eval (some MarkValue.plain)).Nonempty := by
    rw [hsingle]
    exact ⟨cleanWord n,rfl⟩
  obtain ⟨A,hA,hτ,e,he,heL⟩ := typed_initial_kernel_witness R I K
    markTyping.eval τ hHom hK hf _ hne
  rw [hsingle] at heL
  have heq : e = cleanWord n := heL
  exact ⟨A,hA,hτ,by simpa only [heq] using he⟩

theorem full_mark_kernel_length
    (R : MixedRules N Letter) (I : Set N) (K : N → Set (Word Letter))
    (τ : N → Option MarkValue)
    (n κ : Nat) (hL : grammarLanguage R I = fullLanguage n)
    (hf : (grammarLanguage R I).Finite)
    (hHom : ∀ A, K A ⊆ fiber markTyping.eval (τ A))
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) markTyping.eval (τ A)))
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ) : 3*2^n-2 ≤ κ := by
  obtain ⟨A,_,_,he⟩ := clean_word_forced_in_typed_initial_kernel R I K τ n hL hf hHom hK
  simpa only [cleanWord_length] using hκ A (cleanWord n) he

end BracketedDoubling
end KuriyamaMathlib
