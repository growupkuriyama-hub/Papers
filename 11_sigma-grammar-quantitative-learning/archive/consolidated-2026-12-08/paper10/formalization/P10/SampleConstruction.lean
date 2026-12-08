import P10.CharData
import P10.Trim
import P10.Filter

namespace P10
open scoped BigOperators

theorem SamplePlan.exists_from_reachability {S : Signature.{0}} {Q A : Type}
    [Fintype Q] (g : RTG S Q) (a : Algebra S A) (r τ : Nat)
    (rep : Q → Term S) (hRep : ∀ q, g.Derives q (rep q))
    (hsize : ∀ q, (rep q).nodes ≤ τ)
    (hReach : ∀ q, g.Reachable q)
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r)
    (hType : ∀ q f cs, g.rule q f cs →
      (Term.node f (rep ∘ cs)).eval a = (rep q).eval a) :
    ∃ w : SamplePlan g a, w.rep = rep ∧
      ∀ q, (w.ctx q).nodes + (1+r*τ) ≤ Fintype.card Q * (1+r*τ) := by
  classical
  have hctx (q : Q) : ∃ c : Context S,
      (∃ z, g.start z ∧ g.ContextDerives z c q) ∧
      (g.start q → c = .hole) ∧
      c.nodes + (1+r*τ) ≤ Fintype.card Q * (1+r*τ) := by
    by_cases hStart : g.start q
    · refine ⟨.hole, ⟨q,hStart,.hole q⟩, (fun _ => rfl), ?_⟩
      have hN : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      simpa [Context.nodes] using Nat.mul_le_mul_right (1+r*τ) hN
    · obtain ⟨z,c,hz,hc,hdepth⟩ := g.exists_short_reaching_context (hReach q)
      obtain ⟨d,hd,hdepth',hds⟩ := hc.reweight rep hRep r τ hsize hrank
      refine ⟨d,⟨z,hz,hd⟩,(fun hs => False.elim (hStart hs)),?_⟩
      have hmul := Nat.mul_le_mul_right (1+r*τ) hdepth
      rw [Nat.add_mul,Nat.one_mul,← hdepth'] at hmul
      exact (Nat.add_le_add_right hds _).trans hmul
  choose c hc hstart hbound using hctx
  exact ⟨⟨rep,hRep,c,hc,hstart,hType⟩,rfl,hbound⟩

theorem RTG.realized_representative_bound {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (p : Q × A)
    (h : g.realizes a p.1 p.2) :
    ∃ t, g.Derives p.1 t ∧ t.eval a = p.2 ∧ t.nodes ≤ g.typedThickness a := by
  obtain ⟨t,⟨ht,he⟩,hsize,_⟩ := minimumSize_attains h
  refine ⟨t,ht,he,?_⟩
  rw [hsize]
  exact Finset.le_sup (f := fun q : Q × A => minimumSize (fun t => g.Derives q.1 t ∧ t.eval a = q.2))
    ((g.mem_realizedPairs a p).mpr h)

theorem RTG.trim_refine_state_count {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) :
    Fintype.card (g.refine a (fun _ => True)).TrimState ≤ (g.realizedPairs a).card := by
  let m := g.refine a (fun _ => True)
  let f (p : m.TrimState) : ↥(g.realizedPairs a) :=
    ⟨p.val,(g.mem_realizedPairs a p.val).mpr (by
      obtain ⟨t,ht⟩ := p.property.1
      obtain ⟨hs,he⟩ := g.refine_sound a (fun _ => True) ht
      exact ⟨t,hs,he⟩)⟩
  have h := Fintype.card_le_of_injective f (by
    intro x y he
    have hv : x.val = y.val := congrArg (fun p : ↥(g.realizedPairs a) => p.val) he
    exact Subtype.ext hv)
  simpa [Fintype.card_coe] using h

theorem RTG.trim_refine_sample_plan {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (r : Nat)
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r) :
    let m := g.refine a (fun _ => True)
    let k := m.trim
    ∃ w : SamplePlan k a,
    (∀ q, (w.rep q).nodes ≤ g.typedThickness a) ∧
    (∀ q, (w.ctx q).nodes + (1+r*g.typedThickness a) ≤
      Fintype.card m.TrimState * (1+r*g.typedThickness a)) ∧
    (∀ q f cs, k.rule q f cs → S.arity f ≤ r) := by
  classical
  intro m k
  have hRep (q : m.TrimState) :
      ∃ t, k.Derives q t ∧ t.eval a = q.val.2 ∧ t.nodes ≤ g.typedThickness a := by
    obtain ⟨t,ht⟩ := q.property.1
    obtain ⟨hg,he⟩ := g.refine_sound a (fun _ => True) ht
    obtain ⟨u,hu,hu',hs⟩ := g.realized_representative_bound a q.val ⟨t,hg,he⟩
    have hp : m.Derives (q.val.1,u.eval a) u := g.refine_complete a (fun _ => True) hu
    have heq : (q.val.1,u.eval a) = q.val := Prod.ext rfl hu'
    have hpm : m.Derives q.val u := heq ▸ hp
    exact ⟨u,m.trim_derives hpm q.property,hu',hs⟩
  choose rep hrep htype hsize using hRep
  have hr : ∀ q f cs, k.rule q f cs → S.arity f ≤ r := by
    intro q f cs h
    exact hrank q.val.1 f (fun i => (cs i).val.1) h.1
  have hT : ∀ q f cs, k.rule q f cs → (Term.node f (rep ∘ cs)).eval a = (rep q).eval a := by
    intro q f cs h
    rw [Term.eval,htype]
    simp only [Function.comp_apply,htype]
    exact h.2
  obtain ⟨w,hw,hctx⟩ := SamplePlan.exists_from_reachability k a r (g.typedThickness a)
    rep hrep hsize m.trim_reachable hr hT
  exact ⟨w,fun q => by simpa [hw] using hsize q,hctx,hr⟩

end P10
