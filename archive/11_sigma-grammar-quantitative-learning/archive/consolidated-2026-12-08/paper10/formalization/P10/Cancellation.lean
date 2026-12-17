import P10.Cuts

namespace P10
open scoped BigOperators

-- Hole locations, rather than externally assigned names, are the indices.
-- At a fork the dependent sum keeps different children's holes disjoint.
inductive LinearContext (S : Signature.{0}) : Type → Type 1
  | ground (t : Term S) : LinearContext S PEmpty
  | hole : LinearContext S PUnit
  | fork (f : S.Symbol) {H : Fin (S.arity f) → Type}
      (cs : ∀ i, LinearContext S (H i)) : LinearContext S (Sigma H)

def LinearContext.value {S : Signature.{0}} (a : Algebra S A) {H : Type} :
    LinearContext S H → (H → A) → A
  | .ground t, _ => t.eval a
  | .hole, v => v PUnit.unit
  | .fork f cs, v => a.op f fun i => (cs i).value a fun h => v ⟨i,h⟩

def RTG.Cut.toLinear {S : Signature.{0}} {Q : Type} {g : RTG S Q}
    {q : Q} {t : Term S} : (c : g.Cut q t) → LinearContext S c.holes
  | .keep _ => .ground t
  | .hole _ => .hole
  | @fork _ _ _ _ f _ _ _ cs => .fork f fun i => (cs i).toLinear

theorem RTG.Cut.eval_plug {S : Signature.{0}} {Q : Type} {g : RTG S Q}
    (a : Algebra S A) {q : Q} {t : Term S} (c : g.Cut q t) (v : c.holes → Term S) :
    (c.plug v).eval a = c.toLinear.value a (fun i => (v i).eval a) := by
  induction c with
  | keep => rfl
  | hole => rfl
  | fork hr cs ih =>
    simp only [plug, Term.eval, toLinear, LinearContext.value]
    congr 1
    funext i
    exact ih i _

def NonleafValues {S : Signature.{0}} (a : Algebra S A) (p : A) : Prop :=
  ∃ t : Term S, 2 ≤ t.nodes ∧ t.eval a = p

def switchAt {H : Type} {A : Type*} [DecidableEq H]
    (U : Finset H) (p p' : H → A) (i : H) : A :=
  if i ∈ U then p' i else p i

def FullySensitive {S : Signature.{0}} (a : Algebra S A) {H : Type}
    [DecidableEq H] (c : LinearContext S H) (p p' : H → A) : Prop :=
  ∀ U : Finset H, U.Nonempty → c.value a (switchAt U p p') ≠ c.value a p

-- For positive κ this is the statement that no fully sensitive
-- configuration with both endpoints in D has κ or more holes.
def CancellationBound {S : Signature.{0}} (a : Algebra S A) (κ : Nat) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (c : LinearContext S H) (p p' : H → A),
    (∀ i, NonleafValues a (p i)) → (∀ i, NonleafValues a (p' i)) →
    κ ≤ Fintype.card H → ¬ FullySensitive a c p p'

theorem RTG.nonleaf_shortening {S : Signature.{0}} {Q : Type} {g : RTG S Q}
    {q : Q} {t : Term S} {r θ : Nat} (hd : g.Derives q t) (ht : 2 ≤ t.nodes)
    (hord : ∀ q, ∃ u, g.Derives q u ∧ u.nodes ≤ θ)
    (hrank : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    ∃ u, g.Derives q u ∧ 2 ≤ u.nodes ∧ u.nodes ≤ 1 + r*θ := by
  classical
  cases hd with
  | @node q f qs cs hr hc =>
    choose ts hts hsmall using fun i : Fin (S.arity f) => hord (qs i)
    refine ⟨.node f ts, .node hr hts, ?_, ?_⟩
    · have hf : 0 < S.arity f := by
        by_contra! hn
        have hz : (∑ i, (cs i).nodes) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have := i.isLt
          omega
        rw [Term.nodes_node, hz] at ht
        omega
      let i : Fin (S.arity f) := ⟨0,hf⟩
      have hs : (ts i).nodes ≤ ∑ j, (ts j).nodes :=
        Finset.single_le_sum (f := fun j => (ts j).nodes)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hh := (ts i).nodes_pos
      rw [Term.nodes_node]
      omega
    · rw [Term.nodes_node]
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ : Fin (S.arity f), θ := Finset.sum_le_sum (fun i _ => hsmall i)
        _ = S.arity f * θ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hrank q f qs hr)

theorem RTG.frontier_below_cancellation {S : Signature.{0}} {Q : Type}
    {g : RTG S Q} {a : Algebra S A} {q : Q} {t : Term S} {r θ κ : Nat}
    (hd : g.Derives q t) (hmin : g.TypedMinimal a q t)
    (hord : ∀ q, ∃ u, g.Derives q u ∧ u.nodes ≤ θ)
    (hrank : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hcan : CancellationBound a κ) :
    t.bigLeaves (1+r*θ) < κ := by
  classical
  obtain ⟨c, hc, hb⟩ := g.frontier_cut hd (1+r*θ)
  letI := c.finiteHoles
  by_contra! hmany
  have hbig (i : c.holes) : 2 ≤ (c.focus i).2.nodes := by
    have h := (hb i).1
    omega
  choose b hbd hb2 hbsmall using fun i : c.holes =>
    g.nonleaf_shortening (c.focus_derives i) (hbig i) hord hrank
  let o : c.holes → Term S := fun i => (c.focus i).2
  let p : c.holes → A := fun i => (o i).eval a
  let p' : c.holes → A := fun i => (b i).eval a
  have hcard : κ ≤ Fintype.card c.holes := by
    rw [c.card_holes, hc]
    exact hmany
  have hs := hcan c.holes c.toLinear p p'
    (fun i => ⟨o i, hbig i, rfl⟩) (fun i => ⟨b i, hb2 i, rfl⟩) hcard
  unfold FullySensitive at hs
  push_neg at hs
  obtain ⟨U, hU, he⟩ := hs
  let v : c.holes → Term S := switchAt U o b
  have hv : g.Derives q (c.plug v) := c.plug_derives v (by
    intro i
    by_cases h : i ∈ U
    · simpa [v,switchAt,h] using hbd i
    · simpa [v,switchAt,h,o] using c.focus_derives i)
  have hsmall (i : c.holes) : (b i).nodes < (o i).nodes := (hbsmall i).trans_lt (hb i).1
  have hlt : (c.plug v).nodes < (c.plug o).nodes := by
    apply c.nodes_plug_lt
    · intro i
      by_cases h : i ∈ U
      · simpa [v,switchAt,h] using (hsmall i).le
      · simp [v,switchAt,h]
    · obtain ⟨i,hi⟩ := hU
      exact ⟨i, by simpa [v,switchAt,hi] using hsmall i⟩
  have hev : (c.plug v).eval a = (c.plug o).eval a := by
    rw [c.eval_plug, c.eval_plug]
    convert he using 2
    funext i
    by_cases h : i ∈ U <;> simp [v, p, p', switchAt, h]
  have ho : c.plug o = t := c.plug_original
  rw [ho] at hlt hev
  exact (Nat.not_le_of_lt hlt) (hmin _ hv hev)

theorem RTG.cancellation_size_bound {S : Signature.{0}} {Q A : Type}
    {g : RTG S Q} {a : Algebra S A} [Fintype Q] [Fintype A]
    {q : Q} {t : Term S} {r θ κ : Nat}
    (hd : g.Derives q t) (hmin : g.TypedMinimal a q t) (hr : 1 ≤ r)
    (hord : ∀ q, ∃ u, g.Derives q u ∧ u.nodes ≤ θ)
    (hrank : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hcan : CancellationBound a κ) :
    let T := 1+r*θ
    t.nodes ≤ T + (κ-1)*(g.realizedPairs a).card*(1+(r-1)*T) := by
  intro T
  have hb := g.typedMinimal_nodes_bound (threshold := T) hd hmin hr hrank
  have hκ := g.frontier_below_cancellation hd hmin hord hrank hcan
  have hle : t.bigLeaves T ≤ κ-1 := by dsimp only [T]; omega
  exact hb.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _)

end P10
