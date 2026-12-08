import P10.Paths
import P10.Evidence

namespace P10

theorem RTG.simulate {S : Signature} (g : RTG S Q) (g' : RTG S Q')
    (m : Q → Q')
    (hr : ∀ q f cs, g.rule q f cs → g'.rule (m q) f (m ∘ cs))
    {q : Q} {t : Term S} (ht : g.Derives q t) : g'.Derives (m q) t := by
  induction ht with
  | node h _ ih => exact .node (hr _ _ _ h) ih

theorem RTG.simulate_lang {S : Signature} (g : RTG S Q) (g' : RTG S Q')
    (m : Q → Q') (hs : ∀ q, g.start q → g'.start (m q))
    (hr : ∀ q f cs, g.rule q f cs → g'.rule (m q) f (m ∘ cs))
    {t : Term S} (ht : g.lang t) : g'.lang t := by
  obtain ⟨q,hq,hd⟩ := ht
  exact ⟨m q,hs q hq,g.simulate g' m hr hd⟩

namespace Reconstruction

def Supported {S : Signature.{0}} (D : Set (Term S)) (t : Term S) : Prop :=
  ∃ c : Context S, c.fill t ∈ D

abbrev Subterms {S : Signature.{0}} (D : Set (Term S)) :=
  {t : Term S // Supported D t}

theorem supported_child {S : Signature.{0}} {D : Set (Term S)}
    {f : S.Symbol} {cs : Fin (S.arity f) → Term S}
    (hs : Supported D (.node f cs)) (i : Fin (S.arity f)) :
    Supported D (cs i) := by
  obtain ⟨c,hc⟩ := hs
  let d : Context S := .step f i (fun j _ => cs j) .hole
  refine ⟨c.compose d, ?_⟩
  rw [Context.fill_compose, Context.step_fill_child f cs i .hole (cs i) rfl]
  exact hc

def Step {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) (t u : Subterms D) : Prop :=
  t.val.eval a = u.val.eval a ∧ ∃ c : Context S, c.fill t.val ∈ D ∧ c.fill u.val ∈ D

def stateSetoid {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) :
    Setoid (Subterms D) :=
  ⟨Relation.EqvGen (Step a D),
    ⟨fun x => Relation.EqvGen.refl x, fun h => Relation.EqvGen.symm _ _ h,
      fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩⟩

abbrev State {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) :=
  Quotient (stateSetoid a D)

def cls {S : Signature.{0}} (a : Algebra S A) {D : Set (Term S)} (t : Subterms D) :
    State a D := Quotient.mk _ t

theorem step_eq {S : Signature.{0}} {a : Algebra S A} {D : Set (Term S)}
    {t u : Subterms D} (h : Step a D t u) : cls a t = cls a u :=
  @Quotient.sound _ (stateSetoid a D) _ _ (Relation.EqvGen.rel _ _ h)

def grammar {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) :
    RTG S (State a D) where
  start q := ∃ (t : Subterms D), t.val ∈ D ∧ q = cls a t
  rule q f qs := ∃ (cs : Fin (S.arity f) → Term S) (ht : Supported D (.node f cs)),
    q = cls a ⟨.node f cs, ht⟩ ∧
      ∀ i, qs i = cls a ⟨cs i, supported_child ht i⟩

def output {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) : Set (Term S) :=
  (grammar a D).lang

theorem classes_sound {S : Signature.{0}} {a : Algebra S A} {D L : Set (Term S)}
    (hsub : HSubstitutable a L) (hDL : D ⊆ L) {t u : Subterms D}
    (h : cls a t = cls a u) : Distribution L t.val = Distribution L u.val := by
  have he : Relation.EqvGen (Step a D) t u := @Quotient.exact _ (stateSetoid a D) _ _ h
  clear h
  induction he with
  | rel t u h =>
    obtain ⟨hv,c,ht,hu⟩ := h
    exact hsub t.val u.val hv ⟨c,hDL ht,hDL hu⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem derives_distribution {S : Signature.{0}} {a : Algebra S A} {D L : Set (Term S)}
    (hsub : HSubstitutable a L) (hDL : D ⊆ L) {q : State a D} {t : Term S}
    (h : (grammar a D).Derives q t) :
    ∀ u : Subterms D, q = cls a u → Distribution L t = Distribution L u.val := by
  induction h with
  | @node q f qs ts hr hc ih =>
    obtain ⟨cs,hs,hq,hh⟩ := hr
    intro u hu
    exact (distribution_node_congruence L f ts cs
      (fun i => ih i ⟨cs i,supported_child hs i⟩ (hh i))).trans
      (classes_sound hsub hDL (hq.symm.trans hu))

theorem sound {S : Signature.{0}} {a : Algebra S A} {D L : Set (Term S)}
    (hsub : HSubstitutable a L) (hDL : D ⊆ L) : output a D ⊆ L := by
  rintro t ⟨q,hq,hd⟩
  obtain ⟨u,hu,hqu⟩ := hq
  have he := derives_distribution hsub hDL hd u hqu
  exact (congrFun he Context.hole).mpr (hDL hu)

def liftSubterms {S : Signature.{0}} {D E : Set (Term S)} (h : D ⊆ E) :
    Subterms D → Subterms E :=
  fun t => ⟨t.val,by obtain ⟨c,hc⟩ := t.property; exact ⟨c,h hc⟩⟩

theorem lift_eqv {S : Signature.{0}} (a : Algebra S A) {D E : Set (Term S)}
    (h : D ⊆ E) {t u : Subterms D} (he : Relation.EqvGen (Step a D) t u) :
    Relation.EqvGen (Step a E) (liftSubterms h t) (liftSubterms h u) := by
  induction he with
  | rel t u ht =>
    obtain ⟨hm,c,hc,hd⟩ := ht
    exact .rel _ _ ⟨hm,c,h hc,h hd⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def liftState {S : Signature.{0}} (a : Algebra S A) {D E : Set (Term S)} (h : D ⊆ E) :
    State a D → State a E :=
  @Quotient.map _ _ (stateSetoid a D) (stateSetoid a E) (liftSubterms h)
    (by intro t u he; exact lift_eqv a h he)

theorem lift_cls {S : Signature.{0}} (a : Algebra S A) {D E : Set (Term S)}
    (h : D ⊆ E) (t : Subterms D) :
    liftState a h (cls a t) = cls a (liftSubterms h t) := rfl

theorem monotone {S : Signature.{0}} (a : Algebra S A) :
    Monotone (output a) := by
  intro D E h t ht
  apply (grammar a D).simulate_lang (grammar a E) (liftState a h) _ _ ht
  · rintro q ⟨u,hu,rfl⟩
    exact ⟨liftSubterms h u,h hu,rfl⟩
  · intro q f qs hr
    obtain ⟨cs,ht,hq,hc⟩ := hr
    have ht' : Supported E (.node f cs) := (liftSubterms h ⟨_,ht⟩).property
    refine ⟨cs,ht',?_,?_⟩
    · rw [hq,lift_cls]
      rfl
    · intro i
      change liftState a h (qs i) = _
      rw [hc i,lift_cls]
      rfl

end Reconstruction

end P10
