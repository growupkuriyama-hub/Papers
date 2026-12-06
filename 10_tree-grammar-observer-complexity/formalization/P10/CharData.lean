import P10.ReconFinite
import P10.RareBudget
import P10.Thickness

namespace P10
open scoped BigOperators

structure SamplePlan {S : Signature.{0}} {Q : Type} (g : RTG S Q)
    (a : Algebra S A) where
  rep : Q → Term S
  acceptsRep : ∀ q, g.Derives q (rep q)
  ctx : Q → Context S
  connects : ∀ q, ∃ z, g.start z ∧ g.ContextDerives z (ctx q) q
  startHole : ∀ q, g.start q → ctx q = .hole
  typeRule : ∀ q f cs, g.rule q f cs →
    (Term.node f (rep ∘ cs)).eval a = (rep q).eval a

namespace SamplePlan

variable {S : Signature.{0}} {Q : Type} {g : RTG S Q} {a : Algebra S A}

def stateDatum (w : SamplePlan g a) (q : Q) : Term S := (w.ctx q).fill (w.rep q)

def ruleRoot (w : SamplePlan g a) (z : g.Rules) : Term S :=
  .node z.val.2.1 (w.rep ∘ z.val.2.2)

def ruleDatum (w : SamplePlan g a) (z : g.Rules) : Term S :=
  (w.ctx z.val.1).fill (w.ruleRoot z)

noncomputable def samples [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) :
    Finset (Term S) :=
  open Classical in (Finset.univ.image w.stateDatum) ∪ (Finset.univ.image w.ruleDatum)

theorem mem_state [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) (q : Q) :
    w.stateDatum q ∈ w.samples := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩

theorem mem_rule [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) (z : g.Rules) :
    w.ruleDatum z ∈ w.samples := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

theorem samples_sound [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) :
    (w.samples : Set (Term S)) ⊆ g.lang := by
  classical
  intro t ht
  change t ∈ w.samples at ht
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,hs,hctx⟩ := w.connects q
    exact ⟨s,hs,hctx.plug (w.acceptsRep q)⟩
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,hs,hctx⟩ := w.connects z.val.1
    exact ⟨s,hs,hctx.plug (.node z.property (fun i => w.acceptsRep (z.val.2.2 i)))⟩

theorem rep_supported [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) (q : Q) :
    Reconstruction.Supported (w.samples : Set (Term S)) (w.rep q) :=
  ⟨w.ctx q,w.mem_state q⟩

theorem samples_complete [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) :
    ∀ {t}, g.lang t → t ∈ Reconstruction.output a (w.samples : Set (Term S)) := by
  let D : Set (Term S) := w.samples
  let m (q : Q) : Reconstruction.State a D :=
    Reconstruction.cls a ⟨w.rep q,w.rep_supported q⟩
  intro t ht
  apply g.simulate_lang (Reconstruction.grammar a D) m _ _ ht
  · intro q hq
    refine ⟨⟨w.rep q,w.rep_supported q⟩,?_ ,rfl⟩
    have hs := w.mem_state q
    simpa only [stateDatum,w.startHole q hq,Context.fill] using hs
  · intro q f cs hr
    let z : g.Rules := ⟨(q,⟨f,cs⟩),hr⟩
    have hs : Reconstruction.Supported D (Term.node f (w.rep ∘ cs)) :=
      ⟨w.ctx q,w.mem_rule z⟩
    have he : Reconstruction.Step a D ⟨w.rep q,w.rep_supported q⟩
        ⟨.node f (w.rep ∘ cs),hs⟩ :=
      ⟨(w.typeRule q f cs hr).symm,w.ctx q,w.mem_state q,w.mem_rule z⟩
    exact ⟨w.rep ∘ cs,hs,Reconstruction.step_eq he,fun i => rfl⟩

theorem characteristic [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a)
    (hsub : HSubstitutable a g.lang) :
    CharSample (Reconstruction.output a) id g.lang (w.samples : Set (Term S)) := by
  refine ⟨w.samples.finite_toSet,w.samples_sound,?_⟩
  intro D _ hD hsubD
  apply Set.Subset.antisymm (Reconstruction.sound hsub hsubD)
  intro t ht
  exact Reconstruction.monotone a hD (w.samples_complete ht)

theorem samples_card_le [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a) :
    w.samples.card ≤ Fintype.card Q + Fintype.card g.Rules := by
  classical
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      (Finset.card_image_le.trans_eq Finset.card_univ))

theorem sample_nodes_le [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a)
    {N r τ : Nat} (hrep : ∀ q, (w.rep q).nodes ≤ τ)
    (hctx : ∀ q, (w.ctx q).nodes + (1+r*τ) ≤ N*(1+r*τ))
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r)
    {t : Term S} (ht : t ∈ w.samples) : t.nodes ≤ N*(1+r*τ) := by
  classical
  rcases Finset.mem_union.mp ht with h | h
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    rw [stateDatum,Context.nodes_fill]
    have hτ : τ ≤ 1+r*τ ∨ r=0 := by
      by_cases h : r=0
      · exact .inr h
      · exact .inl ((Nat.le_mul_of_pos_left τ (Nat.pos_of_ne_zero h)).trans (Nat.le_add_left _ _))
    rcases hτ with hh | hr0
    · exact (Nat.add_le_add_left ((hrep q).trans hh) _).trans (hctx q)
    · have e := g.nodes_of_nullary_derivation (w.acceptsRep q)
        (fun q' f cs hRule => hr0 ▸ hrank q' f cs hRule)
      simpa only [e,hr0,Nat.zero_mul,Nat.add_zero] using hctx q
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    have hsum : (∑ i, (w.rep (z.val.2.2 i)).nodes) ≤ r*τ := by
      calc
        _ ≤ ∑ _ : Fin (S.arity z.val.2.1), τ :=
          Finset.sum_le_sum (fun i _ => hrep (z.val.2.2 i))
        _ = S.arity z.val.2.1 * τ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hrank _ _ _ z.property)
    rw [ruleDatum,Context.nodes_fill,ruleRoot,Term.nodes_node]
    exact (Nat.add_le_add_left (Nat.add_le_add_left hsum 1) _).trans (hctx z.val.1)

theorem sample_total_nodes [Fintype Q] [Fintype g.Rules] (w : SamplePlan g a)
    {N r τ : Nat} (hN : Fintype.card Q ≤ N)
    (hrep : ∀ q, (w.rep q).nodes ≤ τ)
    (hctx : ∀ q, (w.ctx q).nodes + (1+r*τ) ≤ N*(1+r*τ))
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r) :
    (∑ t ∈ w.samples, t.nodes) ≤
      (N + Fintype.card g.Rules)*N*(1+r*τ) := by
  calc
    _ ≤ ∑ _ ∈ w.samples, N*(1+r*τ) :=
      Finset.sum_le_sum fun _ ht => w.sample_nodes_le hrep hctx hrank ht
    _ = w.samples.card * (N*(1+r*τ)) := by simp
    _ ≤ (N + Fintype.card g.Rules)*N*(1+r*τ) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (w.samples_card_le.trans (Nat.add_le_add_right hN _))

end SamplePlan
end P10
