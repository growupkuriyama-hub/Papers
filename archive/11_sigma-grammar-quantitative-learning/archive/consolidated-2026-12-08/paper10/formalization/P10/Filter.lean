import P10.Distribution
import Mathlib.Data.Fintype.Prod

namespace P10

def RTG.refine {S : Signature} (g : RTG S Q) (a : Algebra S A)
    (F : A → Prop) : RTG S (Q × A) where
  start q := g.start q.1 ∧ F q.2
  rule q f qs := g.rule q.1 f (fun i => (qs i).1) ∧
    a.op f (fun i => (qs i).2) = q.2

theorem RTG.refine_sound {S : Signature} (g : RTG S Q) (a : Algebra S A)
    (F : A → Prop) {q : Q × A} {t : Term S}
    (h : (g.refine a F).Derives q t) :
    g.Derives q.1 t ∧ t.eval a = q.2 := by
  induction h with
  | node hr _ ih =>
    obtain ⟨hbase, htype⟩ := hr
    refine ⟨RTG.Derives.node hbase (fun i => (ih i).1), ?_⟩
    simpa only [Term.eval, funext fun i => (ih i).2] using htype

theorem RTG.refine_complete {S : Signature} (g : RTG S Q) (a : Algebra S A)
    (F : A → Prop) {q : Q} {t : Term S} (h : g.Derives q t) :
    (g.refine a F).Derives (q, t.eval a) t := by
  induction h with
  | node hr hc ih =>
    exact RTG.Derives.node ⟨hr, rfl⟩ ih

theorem RTG.lang_refine {S : Signature} (g : RTG S Q) (a : Algebra S A)
    (F : A → Prop) : (g.refine a F).lang = TypeFilter a F g.lang := by
  funext t
  apply propext
  constructor
  · rintro ⟨⟨q, p⟩, ⟨hq, hp⟩, hd⟩
    have he := g.refine_sound a F hd
    exact ⟨⟨q, hq, he.1⟩, he.2.symm ▸ hp⟩
  · rintro ⟨⟨q, hq, hd⟩, hp⟩
    exact ⟨(q, t.eval a), ⟨hq, hp⟩, g.refine_complete a F hd⟩

def Regular {S : Signature} (L : Term S → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (g : RTG S Q), g.lang = L

theorem regular_filter {S : Signature} {A : Type} (a : Algebra S A) [Fintype A]
    {L : Term S → Prop} (F : A → Prop) (h : Regular L) :
    Regular (TypeFilter a F L) := by
  obtain ⟨Q, inst, g, hg⟩ := h
  subst L
  exact ⟨Q × A, inferInstance, g.refine a F, g.lang_refine a F⟩

end P10
