import KuriyamaMathlib.CFG.ReversalSemantics
import KuriyamaMathlib.CFG.SingletonContextCompression

/-! Suffix compression transported through reversal. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem singleton_suffix_compression [Fintype N]
    (R : MixedRules N α) (I : Set N) (K : N → Word α)
    (hK : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) {K A}))
    (κ ρ : Nat) (hκ : ∀ A, (K A).length≤κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (hf : (grammarLanguage R I).Finite) (a b : Word α)
    (hw : a++b∈grammarLanguage R I) :
    ∃ b', a++b'∈grammarLanguage R I ∧
      ContextExpands (grammarLanguage R I) b' b ∧
      b'.length≤ρ*Fintype.card N*max κ 1 := by
  have hf' : (grammarLanguage (reverseMixedRules R) I).Finite := by
    rw [reverse_grammarLanguage]
    exact hf.preimage (show Function.Injective (List.reverse : Word α → Word α) from
      fun x y h => by simpa using congrArg List.reverse h).injOn
  have hr : ∀ A rhs, reverseMixedRules R A rhs → rhs.length≤ρ := by
    intro A rhs h
    simpa using hρ A rhs.reverse h
  have hw' : b.reverse++a.reverse∈grammarLanguage (reverseMixedRules R) I := by
    rw [reverse_grammarLanguage]
    change (b.reverse++a.reverse).reverse∈grammarLanguage R I
    simpa [List.reverse_append] using hw
  obtain ⟨v,hv,hex,hlen⟩ := singleton_prefix_compression (reverseMixedRules R) I
    (fun A => (K A).reverse) (reverse_singleton_spp R I K hK) κ ρ
    (fun A => by simpa using hκ A) hr hf' b.reverse a.reverse hw'
  rw [reverse_grammarLanguage] at hv
  refine ⟨v.reverse,?_,?_,by simpa using hlen⟩
  · change (v++a.reverse).reverse∈grammarLanguage R I at hv
    simpa [List.reverse_append] using hv
  · intro p q h
    have hh : q.reverse++v++p.reverse∈grammarLanguage (reverseMixedRules R) I := by
      rw [reverse_grammarLanguage]
      change (q.reverse++v++p.reverse).reverse∈grammarLanguage R I
      simpa [List.reverse_append,List.append_assoc] using h
    have hh' := hex q.reverse p.reverse hh
    rw [reverse_grammarLanguage] at hh'
    change (q.reverse++b.reverse++p.reverse).reverse∈grammarLanguage R I at hh'
    simpa [List.reverse_append,List.append_assoc] using hh'

end KuriyamaMathlib
