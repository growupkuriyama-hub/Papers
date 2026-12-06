import P10.Role
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace P10

open scoped BigOperators

def Context.nodes {S : Signature} : Context S → Nat
  | .hole => 0
  | .step _ j side c =>
    1 + (∑ i, if h : i = j then 0 else (side i h).nodes) + c.nodes

theorem Context.nodes_fill {S : Signature} (c : Context S) (t : Term S) :
    (c.fill t).nodes = c.nodes + t.nodes := by
  induction c with
  | hole => simp [fill, nodes]
  | step f j side c ih =>
    simp only [fill, Term.nodes, List.sum_ofFn, nodes]
    have h :
        (fun i => (if h : i = j then c.fill t else side i h).nodes) =
        (fun i => (if h : i = j then 0 else (side i h).nodes) +
          (if i = j then (c.fill t).nodes else 0)) := by
      funext i
      by_cases he : i = j <;> simp [he]
    simp only [h, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ih]
    omega

theorem Context.nodes_pos {S : Signature} (c : Context S) (hc : c ≠ .hole) :
    0 < c.nodes := by
  cases c with
  | hole => exact False.elim (hc rfl)
  | step f j side inner =>
    simp only [nodes]
    omega

inductive RTG.ContextDerives {S : Signature} (g : RTG S Q) :
    Q → Context S → Q → Prop
  | hole (q) : ContextDerives g q .hole q
  | step {q f qs j side c p} :
      g.rule q f qs →
      (∀ i (hi : i ≠ j), g.Derives (qs i) (side i hi)) →
      ContextDerives g (qs j) c p →
      ContextDerives g q (.step f j side c) p

theorem RTG.ContextDerives.plug {S : Signature} {g : RTG S Q}
    {q q' : Q} {c : Context S} {t : Term S} (hc : g.ContextDerives q c q')
    (ht : g.Derives q' t) : g.Derives q (c.fill t) := by
  induction hc with
  | hole q => exact ht
  | @step q f qs j side c p hr hs _ ih =>
    apply RTG.Derives.node hr
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [dif_pos rfl] using ih ht
    · simpa only [dif_neg hi] using hs i hi

theorem RTG.contextDerives_of_fill {S : Signature} (g : RTG S Q)
    {q : Q} (c : Context S) (t : Term S) (hd : g.Derives q (c.fill t)) :
    ∃ p, g.ContextDerives q c p ∧ g.Derives p t := by
  induction c generalizing q with
  | hole => exact ⟨q, .hole q, hd⟩
  | step f j side inner ih =>
    obtain ⟨qs, hr, hs⟩ := (g.derives_node_iff q f _).mp hd
    have hj : g.Derives (qs j) (inner.fill t) := by simpa using hs j
    obtain ⟨p, hin, hp⟩ := ih hj
    refine ⟨p, .step hr ?_ hin, hp⟩
    intro i hi
    simpa only [dif_neg hi] using hs i

theorem RTG.no_repeat_typed_pair {S : Signature} (g : RTG S Q) (a : Algebra S A)
    {q p : Q} {outside inside : Context S} {u : Term S}
    (ho : g.ContextDerives q outside p)
    (_hi : g.ContextDerives p inside p)
    (hn : inside ≠ .hole)
    (hu : g.Derives p u)
    (he : (inside.fill u).eval a = u.eval a)
    (hmin : ∀ t, g.Derives q t →
      t.eval a = (outside.fill (inside.fill u)).eval a →
      (outside.fill (inside.fill u)).nodes ≤ t.nodes) : False := by
  have hsmall := hmin (outside.fill u) (ho.plug hu)
    (outside.fill_preserves_type a he.symm)
  rw [Context.nodes_fill, Context.nodes_fill, Context.nodes_fill] at hsmall
  have hpos := inside.nodes_pos hn
  omega

end P10
