import KuriyamaMathlib.CFG.ReachingContext

/-! A reachable node whose same-type replacement leaves the language
must have a distinguishing frame. This is the reusable part of
Paper 09 lem:marked-node; it does not depend on finiteness or trees. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem reachable_frame_separates (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (C : N → Set (Context α))
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (C A) ∩ fiber obs (τ A)))
    (A : N) (p q x y : Word α) (hreach : ReachingContext R I A p q)
    (hx : x ∈ LeastClosedLanguage R A)
    (ht : obs x = obs y) (hy : p++y++q ∉ grammarLanguage R I) :
    ∃ c ∈ C A, c.1++x++c.2 ∈ grammarLanguage R I ∧
      c.1++y++c.2 ∉ grammarLanguage R I := by
  classical
  have hx' := leastClosed_subset R hC.1 A hx
  have hxtype : obs x = τ A := hx'.2
  have hytype : y ∈ fiber obs (τ A) := ht.symm.trans hxtype
  by_contra h
  apply hy
  apply reaching_context_sound R I _ hC hreach y
  refine ⟨?_,hytype⟩
  intro c hc
  by_contra hbad
  exact h ⟨c,hc,hx'.1 c hc,hbad⟩

end KuriyamaMathlib
