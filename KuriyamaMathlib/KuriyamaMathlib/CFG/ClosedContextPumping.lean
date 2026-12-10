import KuriyamaMathlib.CFG.ReachablePumping

/-! A genuine local context preserves every closed semantic family,
not only the least one. This permits pumping an enlarged category in
a sound pre-fixed point. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem reaching_context_closed (R : MixedRules N α) (X : N → Set (Word α))
    (hX : GrammarClosed R X) (A B : N) (p q : Word α)
    (h : LocalContext R A B p q) :
    ∀ x ∈ X B, p++x++q ∈ X A := by
  unfold LocalContext at h
  induction h with
  | root C hC =>
    intro x hx
    have he : C=A := hC
    simpa [he] using hx
  | child C D p q l r pre post hp hrule hl hr ih =>
    intro x hx
    have hpre : RhsRealizes X pre l := rhsRealizes_mono (leastClosed_subset R hX) hl
    have hpost : RhsRealizes X post r := rhsRealizes_mono (leastClosed_subset R hX) hr
    have htail : RhsRealizes X (Sum.inl D::post) (x++r) := ⟨x,r,rfl,hx,hpost⟩
    have hw : l++(x++r) ∈ X C :=
      hX C ⟨pre++Sum.inl D::post,hrule,
        rhs_realizes_append X pre (Sum.inl D::post) l (x++r) hpre htail⟩
    simpa only [List.append_assoc] using ih (l++(x++r)) hw

theorem closed_context_pump (R : MixedRules N α) (X : N → Set (Word α))
    (hX : GrammarClosed R X) (A : N) (l r x : Word α)
    (h : LocalContext R A A l r) (hx : x ∈ X A) (t : Nat) :
    pumpWord l r x t ∈ X A := by
  induction t with
  | zero => exact hx
  | succ t ih => exact reaching_context_closed R X hX A A l r h _ ih

end KuriyamaMathlib
