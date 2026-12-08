import P10.RefineCount
import P10.GroupThickness

namespace P10
open scoped BigOperators

theorem RTG.refine_true_lang {S : Signature.{0}} (g : RTG S Q) (a : Algebra S A) :
    (g.refine a (fun _ => True)).lang = g.lang := by
  rw [g.lang_refine]
  funext t
  apply propext
  simp [TypeFilter]

theorem RTG.characteristic_sample_bound {S : Signature.{0}} {Q A : Type}
    [Fintype S.Symbol] [Fintype Q] [Fintype A]
    (g : RTG S Q) (a : Algebra S A) (r : Nat)
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r)
    (hsub : HSubstitutable a g.lang) :
    let m := g.refine a (fun _ => True)
    let k := m.trim
    let N := Fintype.card m.TrimState
    let P' := k.ruleCount
    let τ := g.typedThickness a
    ∃ K : Finset (Term S),
      CharSample (Reconstruction.output a) id g.lang (K : Set (Term S)) ∧
      K.card ≤ N + P' ∧
      (∑ t ∈ K, t.nodes) ≤ (N+P')*N*(1+r*τ) ∧
      (N+P')*N*(1+r*τ) ≤
        (Fintype.card Q * Fintype.card A + g.ruleCount * Fintype.card A ^ r) *
          (Fintype.card Q * Fintype.card A) * (1+r*τ) := by
  classical
  intro m k N P' τ
  letI : Fintype k.Rules := Fintype.ofFinite _
  have hP : P' = Fintype.card k.Rules := Nat.card_eq_fintype_card
  have hLang : k.lang = g.lang := m.trim_lang.trans (g.refine_true_lang a)
  have hN : N ≤ Fintype.card Q * Fintype.card A :=
    (g.trim_refine_state_count a).trans (g.realizedPairs_card_le a)
  have hP' : P' ≤ g.ruleCount * Fintype.card A ^ r :=
    m.trim_ruleCount_le.trans (g.refine_ruleCount_le a (fun _ => True) r hrank)
  obtain ⟨w,hrep,hctx,hr⟩ := g.trim_refine_sample_plan a r hrank
  refine ⟨w.samples, ?_, ?_, ?_, ?_⟩
  · have hs : HSubstitutable a k.lang := hLang.symm ▸ hsub
    exact hLang ▸ w.characteristic hs
  · simpa only [hP] using w.samples_card_le
  · simpa only [hP] using w.sample_total_nodes (N := N) (Nat.le_refl _) hrep hctx hr
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add hN hP') hN)

end P10
