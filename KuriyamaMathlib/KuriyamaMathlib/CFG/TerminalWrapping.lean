import KuriyamaMathlib.CFG.RhsSplit
import KuriyamaMathlib.CFG.KernelAugmentation

/-! Terminal wrapping of a single nonterminal. This avoids repeated
manual inversions of mixed RHSs in the concrete witness grammars. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def wrapRhs (A : N) (p q : Word α) : List (MixedSymbol N α) :=
  p.map Sum.inr ++ [Sum.inl A] ++ q.map Sum.inr

theorem wrapRhs_realizes (X : N → Set (Word α)) (A : N) (p q w : Word α) :
    RhsRealizes X (wrapRhs A p q) w ↔
      ∃ x ∈ X A, w = p++x++q := by
  constructor
  · intro h
    unfold wrapRhs at h
    obtain ⟨u,v,hw,hu,hv⟩ := rhs_realizes_split X
      (p.map Sum.inr ++ [Sum.inl A]) (q.map Sum.inr) w h
    obtain ⟨u₀,x,he,hu₀,hx⟩ := rhs_realizes_split X (p.map Sum.inr) [Sum.inl A] u hu
    have hp := literal_rhs_unique X p u₀ hu₀
    have hq := literal_rhs_unique X q v hv
    rcases hx with ⟨x₀,x₁,hx,hmem,hnil⟩
    have hn : x₁=[] := hnil
    refine ⟨x₀,hmem,?_⟩
    rw [hw,he,hp,hq,hx,hn,List.append_nil]
  · rintro ⟨x,hx,rfl⟩
    have hmid : RhsRealizes X [Sum.inl A] x := ⟨x,[],by simp,hx,rfl⟩
    exact rhs_realizes_append X _ _ _ _
      (rhs_realizes_append X _ _ _ _ (literal_rhs_realizes X p) hmid)
      (literal_rhs_realizes X q)

theorem derive_literal (R : MixedRules N α) (A : N) (w : Word α)
    (hr : R A (w.map Sum.inr)) : w ∈ LeastClosedLanguage R A :=
  leastClosed_closed R A ⟨_,hr,literal_rhs_realizes _ w⟩

theorem derive_wrap (R : MixedRules N α) (A B : N) (p q x : Word α)
    (hr : R A (wrapRhs B p q)) (hx : x ∈ LeastClosedLanguage R B) :
    p++x++q ∈ LeastClosedLanguage R A :=
  leastClosed_closed R A ⟨_,hr,(wrapRhs_realizes _ B p q _).mpr ⟨x,hx,rfl⟩⟩

end KuriyamaMathlib
