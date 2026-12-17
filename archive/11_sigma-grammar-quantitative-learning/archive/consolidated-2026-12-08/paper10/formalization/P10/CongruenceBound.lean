import P10.Thickness

namespace P10
open scoped BigOperators

structure ObserverCongruence {S : Signature.{0}} {A : Type} (a : Algebra S A) where
  eqv : Setoid A
  compatible : ∀ f (v w : Fin (S.arity f) → A),
    (∀ i, eqv.r (v i) (w i)) → eqv.r (a.op f v) (a.op f w)

def ObserverCongruence.toQuot {S : Signature.{0}} {A : Type} {a : Algebra S A}
    (e : ObserverCongruence a) (p : A) : Quotient e.eqv := Quotient.mk e.eqv p

noncomputable def ObserverCongruence.quotAlg {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) : Algebra S (Quotient e.eqv) :=
  ⟨fun f v => e.toQuot (a.op f (fun i => (v i).out))⟩

@[simp] theorem ObserverCongruence.toQuot_eq {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) {p p' : A} :
    e.toQuot p = e.toQuot p' ↔ e.eqv.r p p' :=
  ⟨Quotient.exact,Quotient.sound⟩

theorem ObserverCongruence.op_toQuot {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) (f : S.Symbol) (v : Fin (S.arity f) → A) :
    e.quotAlg.op f (fun i => e.toQuot (v i)) = e.toQuot (a.op f v) := by
  apply Quotient.sound
  apply e.compatible f
  intro i
  apply Quotient.exact
  exact Quotient.out_eq (e.toQuot (v i))

theorem ObserverCongruence.eval_toQuot {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) (t : Term S) :
    t.eval e.quotAlg = e.toQuot (t.eval a) := by
  induction t with
  | node f cs ih =>
    simp only [Term.eval,ih]
    exact e.op_toQuot f _

theorem LinearContext.value_congruent {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {H : Type} (c : LinearContext S H) (e : ObserverCongruence a)
    {v w : H → A} (h : ∀ i, e.eqv.r (v i) (w i)) :
    e.eqv.r (c.value a v) (c.value a w) := by
  induction c with
  | ground => exact e.eqv.refl _
  | hole => exact h _
  | fork f cs ih => exact e.compatible f _ _ (fun i => ih i (fun j => h ⟨i,j⟩))

def CongruenceCancellationBound {S : Signature.{0}} {A : Type} {a : Algebra S A}
    (e : ObserverCongruence a) (κ : Nat) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (c : LinearContext S H) (p p' : H → A),
    (∀ i, NonleafValues a (p i)) → (∀ i, e.eqv.r (p i) (p' i)) →
    κ ≤ Fintype.card H → ¬ FullySensitive a c p p'

theorem RTG.typedThickness_pair_attains {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A)
    (q : Q) (p : A) (h : g.realizes a q p) :
    ∃ t, g.Derives q t ∧ t.eval a = p ∧ t.nodes ≤ g.typedThickness a := by
  obtain ⟨t,⟨ht,he⟩,hs,_⟩ := minimumSize_attains h
  exact ⟨t,ht,he,hs ▸ Finset.le_sup (f := fun x : Q × A =>
    minimumSize (fun t => g.Derives x.1 t ∧ t.eval a = x.2))
    ((g.mem_realizedPairs a (q,p)).mpr h)⟩

theorem RTG.frontier_below_congruence_cancellation {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] {g : RTG S Q} {a : Algebra S A} (e : ObserverCongruence a)
    [Fintype (Quotient e.eqv)] {q : Q} {t : Term S} {T κ : Nat}
    (hd : g.Derives q t) (hmin : g.TypedMinimal a q t)
    (hT : g.typedThickness e.quotAlg ≤ T) (hpos : 1 ≤ T)
    (hcan : CongruenceCancellationBound e κ) : t.bigLeaves T < κ := by
  classical
  obtain ⟨c, hc, hb⟩ := g.frontier_cut hd T
  letI := c.finiteHoles
  by_contra! hmany
  let o : c.holes → Term S := fun i => (c.focus i).2
  let p : c.holes → A := fun i => (o i).eval a
  have hr (i : c.holes) : g.realizes e.quotAlg (c.focus i).1 ((o i).eval e.quotAlg) :=
    ⟨o i,c.focus_derives i,rfl⟩
  choose b hbd hbe hbn using fun i : c.holes => g.typedThickness_pair_attains
    e.quotAlg _ _ (hr i)
  let p' : c.holes → A := fun i => (b i).eval a
  have heq (i : c.holes) : e.eqv.r (p i) (p' i) := by
    apply e.toQuot_eq.mp
    simpa [p,p',e.eval_toQuot] using (hbe i).symm
  have hbig (i : c.holes) : 2 ≤ (o i).nodes := by
    have hh := (hb i).1
    change T < (o i).nodes at hh
    omega
  have hcard : κ ≤ Fintype.card c.holes := by
    rw [c.card_holes, hc]
    exact hmany
  have hs := hcan c.holes c.toLinear p p'
    (fun i => ⟨o i,hbig i,rfl⟩) heq hcard
  unfold FullySensitive at hs
  push_neg at hs
  obtain ⟨U,hU,he⟩ := hs
  let v : c.holes → Term S := switchAt U o b
  have hv : g.Derives q (c.plug v) := c.plug_derives v (by
    intro i
    by_cases hi : i ∈ U
    · simpa [v,switchAt,hi] using hbd i
    · simpa [v,switchAt,hi,o] using c.focus_derives i)
  have hsmall (i : c.holes) : (b i).nodes < (o i).nodes :=
    ((hbn i).trans hT).trans_lt (hb i).1
  have hlt : (c.plug v).nodes < (c.plug o).nodes := by
    apply c.nodes_plug_lt
    · intro i
      by_cases hi : i ∈ U
      · simpa [v,switchAt,hi] using (hsmall i).le
      · simp [v,switchAt,hi]
    · obtain ⟨i,hi⟩ := hU
      exact ⟨i,by simpa [v,switchAt,hi] using hsmall i⟩
  have hev : (c.plug v).eval a = (c.plug o).eval a := by
    rw [c.eval_plug,c.eval_plug]
    convert he using 2
    funext i
    by_cases hi : i ∈ U <;> simp [v,p,p',switchAt,hi]
  have ho : c.plug o = t := c.plug_original
  rw [ho] at hlt hev
  exact (Nat.not_le_of_lt hlt) (hmin _ hv hev)

theorem RTG.typedThickness_of_congruence {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (e : ObserverCongruence a)
    [Fintype (Quotient e.eqv)] (r κ T : Nat)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hT : g.typedThickness e.quotAlg ≤ T)
    (hcan : CongruenceCancellationBound e κ) :
    g.typedThickness a ≤ T + (κ-1)*(g.realizedPairs a).card*(1+(r-1)*T) := by
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hm
  have hreal := (g.mem_realizedPairs a p).mp hm
  obtain ⟨t,⟨ht,he⟩,hs,hmin⟩ := minimumSize_attains hreal
  rw [← hs]
  obtain ⟨u,hu,_,hus⟩ := g.typedThickness_pair_attains e.quotAlg p.1 _ ⟨t,ht,rfl⟩
  have hpos : 1 ≤ T := Nat.le_trans u.nodes_pos (hus.trans hT)
  by_cases hz : r = 0
  · exact (g.nodes_of_nullary_derivation ht (hz ▸ hr)).le.trans
      (hpos.trans (Nat.le_add_right _ _))
  have hm : g.TypedMinimal a p.1 t := fun w hw he' => hmin w ⟨hw,he'.trans he⟩
  have hbase := g.typedMinimal_nodes_bound (threshold := T) ht hm (by omega) hr
  have hk := g.frontier_below_congruence_cancellation e ht hm hT hpos hcan
  have hle : t.bigLeaves T ≤ κ-1 := by omega
  exact hbase.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _)

end P10
