import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

namespace P10

universe u v w
structure Signature where
  Symbol : Type u
  arity : Symbol → Nat

inductive Term (S : Signature.{u}) : Type u
  | node (f : S.Symbol) (children : Fin (S.arity f) → Term S) : Term S

structure Algebra (S : Signature.{u}) (A : Type v) where
  op : (f : S.Symbol) → (Fin (S.arity f) → A) → A

def Term.eval {S : Signature.{u}} (a : Algebra S A) : Term S → A
  | .node f cs => a.op f (fun i => (cs i).eval a)

def Term.nodes {S : Signature.{u}} : Term S → Nat
  | .node _ cs => 1 + (List.ofFn fun i => (cs i).nodes).sum

def Term.height {S : Signature.{u}} : Term S → Nat
  | .node _ cs => 1 + (List.ofFn fun i => (cs i).height).foldr max 0

theorem Term.nodes_pos (t : Term S) : 0 < t.nodes := by
  cases t with
  | node f cs =>
    change 0 < 1 + (List.ofFn fun i => (cs i).nodes).sum
    omega

inductive Context (S : Signature.{u}) : Type u
  | hole : Context S
  | step (f : S.Symbol) (j : Fin (S.arity f))
      (side : (i : Fin (S.arity f)) → i ≠ j → Term S)
      (inner : Context S) : Context S

def Context.fill {S : Signature.{u}} : Context S → Term S → Term S
  | .hole, t => t
  | .step f j side c, t =>
    .node f fun i => if h : i = j then c.fill t else side i h

def Context.value {S : Signature.{u}} (a : Algebra S A) : Context S → A → A
  | .hole, x => x
  | .step f j side c, x =>
    a.op f fun i => if h : i = j then c.value a x else (side i h).eval a

theorem Context.eval_fill {S : Signature.{u}} (a : Algebra S A)
    (c : Context S) (t : Term S) :
    (c.fill t).eval a = c.value a (t.eval a) := by
  induction c with
  | hole => rfl
  | step f j side c ih =>
    simp only [fill, Term.eval, value]
    congr 1
    funext i
    split <;> simp_all

theorem Context.fill_preserves_type {S : Signature.{u}} (a : Algebra S A)
    (c : Context S) {t t' : Term S} (h : t.eval a = t'.eval a) :
    (c.fill t).eval a = (c.fill t').eval a := by
  rw [eval_fill, eval_fill, h]

structure RTG (S : Signature.{u}) (Q : Type w) where
  start : Q → Prop
  rule : Q → (f : S.Symbol) → (Fin (S.arity f) → Q) → Prop

inductive RTG.Derives {S : Signature.{u}} (g : RTG S Q) : Q → Term S → Prop
  | node {q f qs cs} : g.rule q f qs →
      ((i : Fin (S.arity f)) → g.Derives (qs i) (cs i)) →
      g.Derives q (.node f cs)

def RTG.lang (g : RTG S Q) (t : Term S) : Prop :=
  ∃ q, g.start q ∧ g.Derives q t

def RTG.productive (g : RTG S Q) (q : Q) : Prop :=
  ∃ t, g.Derives q t

def RTG.realizes (g : RTG S Q) (a : Algebra S A) (q : Q) (p : A) : Prop :=
  ∃ t, g.Derives q t ∧ t.eval a = p

theorem RTG.minimum_of_nonempty {S : Signature.{u}} (P : Term S → Prop)
    (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ t', P t' → t.nodes ≤ t'.nodes := by
  classical
  have hex : ∃ n : Nat, ∃ t, P t ∧ t.nodes = n := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t.nodes, t, ht, rfl⟩
  obtain ⟨t, ht, hmin⟩ := Nat.find_spec hex
  exact ⟨t, ht, fun t' ht' => hmin ▸ Nat.find_min' hex ⟨t', ht', rfl⟩⟩

theorem RTG.minimum_ordinary (g : RTG S Q) (q : Q) (h : g.productive q) :
    ∃ t, g.Derives q t ∧ ∀ t', g.Derives q t' → t.nodes ≤ t'.nodes :=
  minimum_of_nonempty (g.Derives q) h

theorem RTG.minimum_typed (g : RTG S Q) (a : Algebra S A)
    (q : Q) (p : A) (h : g.realizes a q p) :
    ∃ t, g.Derives q t ∧ t.eval a = p ∧
      ∀ t', g.Derives q t' → t'.eval a = p → t.nodes ≤ t'.nodes := by
  obtain ⟨t, ⟨ht, hp⟩, hmin⟩ := minimum_of_nonempty
    (fun t => g.Derives q t ∧ t.eval a = p) h
  exact ⟨t, ht, hp, fun t' hd hp' => hmin t' ⟨hd, hp'⟩⟩

end P10
