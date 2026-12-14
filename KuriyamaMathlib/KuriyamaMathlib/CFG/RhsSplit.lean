import KuriyamaMathlib.CFG.LeastSemantics

/-! A reusable decomposition of mixed RHS realizations, dual to
rhs_realizes_append. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem rhs_realizes_split (X : N → Set (Word α))
    (r s : List (MixedSymbol N α)) (w : Word α)
    (h : RhsRealizes X (r++s) w) :
    ∃ x y, w = x++y ∧ RhsRealizes X r x ∧ RhsRealizes X s y := by
  induction r generalizing w with
  | nil => exact ⟨[],w,rfl,rfl,h⟩
  | cons a r ih =>
    cases a with
    | inr b =>
      rcases h with ⟨z,rfl,hz⟩
      obtain ⟨x,y,rfl,hx,hy⟩ := ih z hz
      exact ⟨b::x,y,rfl,⟨x,rfl,hx⟩,hy⟩
    | inl A =>
      rcases h with ⟨u,v,rfl,hu,hv⟩
      obtain ⟨x,y,rfl,hx,hy⟩ := ih v hv
      exact ⟨u++x,y,(List.append_assoc _ _ _).symm,⟨u,x,rfl,hu,hx⟩,hy⟩

theorem rhs_realizes_append_iff (X : N → Set (Word α))
    (r s : List (MixedSymbol N α)) (w : Word α) :
    RhsRealizes X (r++s) w ↔
      ∃ x y, w = x++y ∧ RhsRealizes X r x ∧ RhsRealizes X s y := by
  constructor
  · exact rhs_realizes_split X r s w
  · rintro ⟨x,y,rfl,hx,hy⟩
    exact rhs_realizes_append X r s x y hx hy

end KuriyamaMathlib
