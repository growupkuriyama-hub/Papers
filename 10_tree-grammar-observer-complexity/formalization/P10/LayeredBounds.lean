import P10.RankedBounds

namespace P10
open scoped BigOperators

def LinearContext.RankTrace {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (ρ : A → Nat) (k : Nat) {H : Type} :
    LinearContext S H → (H → A) → Prop
  | .ground _, _ => True
  | .hole, p => ρ (p PUnit.unit) = k
  | @fork _ f H cs, p =>
    (∀ i, (cs i).RankTrace a ρ k (fun j => p ⟨i,j⟩)) ∧
    (Nonempty (Sigma H) →
      let v := fun i => (cs i).value a (fun j => p ⟨i,j⟩)
      ρ (a.op f v)=k ∧ ∃ J, ValidRank a ρ f v J ∧ (∀ i, Nonempty (H i) → i∉J))

def LayerCancellationBound {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (ρ : A → Nat) (k κ : Nat) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (c : LinearContext S H) (p p' : H → A),
    c.RankTrace a ρ k p →
    (∀ i, NonleafValues a (p i)) → (∀ i, NonleafValues a (p' i)) →
    κ ≤ Fintype.card H → ¬ FullySensitive a c p p'

theorem RTG.Cut.base_original {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    (a : Algebra S A) {q : Q} {t : Term S} (c : g.Cut q t) :
    c.toLinear.value a (fun i => (c.focus i).2.eval a) = t.eval a := by
  rw [← c.eval_plug,c.plug_original]

theorem RTG.ranked_frontier_cut {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {ρ : A → Nat} {q : Q} {t : Term S} {T k : Nat}
    (had : RankAdmissible a ρ) (hd : g.Derives q t) (hm : g.TypedMinimal a q t)
    (hk : T<t.nodes → ρ (t.eval a)=k)
    (hord : ∀ q, ∃ t, g.Derives q t ∧ t.nodes ≤ T)
    (hlo : ∀ q t, g.Derives q t → g.TypedMinimal a q t → ρ (t.eval a)<k → t.nodes ≤ T) :
    ∃ c : g.Cut q t, c.holeCount = t.bigLeaves T ∧
      (∀ i : c.holes, (c.focus i).2.BottomBig T) ∧
      (Nonempty c.holes → T<t.nodes) ∧
      c.toLinear.RankTrace a ρ k (fun i => (c.focus i).2.eval a) := by
  classical
  induction hd with
  | @node q f qs cs hr hds ih =>
    let t := Term.node f cs
    by_cases ht : T<t.nodes
    · have htk := hk ht
      obtain ⟨J,hJ⟩ := had f (fun i => (cs i).eval a)
      have hb (i : Fin (S.arity f)) (hi : T<(cs i).nodes) :=
        g.validRank_big_child hr hds hm hJ htk hord hlo i hi
      by_cases hc : ∃ i, T<(cs i).nodes
      · choose cuts hcount hfocus hbig htrace using fun i =>
          ih i (hm.child hr hds i) (fun hi => (hb i hi).2)
        have hpos : 1 ≤ ∑ i, (cs i).bigLeaves T := by
          obtain ⟨i,hi⟩ := hc
          have hh : 1 ≤ (cs i).bigLeaves T := by
            generalize he : cs i = u at hi ⊢
            cases u with | node f ds => simp [Term.bigLeaves,hi]
          exact hh.trans (Finset.single_le_sum (f := fun i => (cs i).bigLeaves T)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        refine ⟨.fork hr cuts, ?_,fun i => hfocus i.1 i.2,fun _ => ht, ?_⟩
        · simp only [RTG.Cut.holeCount,hcount,Term.bigLeaves,
            show T<(Term.node f cs).nodes from ht,if_true,max_eq_right hpos]
        · change (∀ i, (cuts i).toLinear.RankTrace a ρ k
              (fun j => ((cuts i).focus j).2.eval a)) ∧ _
          refine ⟨htrace,fun _ => ?_⟩
          simp only [RTG.Cut.focus,RTG.Cut.base_original]
          exact ⟨htk,J,hJ,fun i hi => (hb i (hbig i hi)).1⟩
      · have hsmall (i : Fin (S.arity f)) : (cs i).nodes≤T :=
          Nat.le_of_not_gt fun h => hc ⟨i,h⟩
        have hz (i : Fin (S.arity f)) : (cs i).bigLeaves T=0 := by
          have hi := hsmall i
          generalize he : cs i = u at hi ⊢
          cases u with | node f ds => simp [Term.bigLeaves,Nat.not_lt.mpr hi]
        refine ⟨.hole (.node hr hds),?_,fun _ => ⟨ht,hsmall⟩,fun _ => ht,htk⟩
        simp [RTG.Cut.holeCount,Term.bigLeaves,show T<(Term.node f cs).nodes from ht,hz]
    · refine ⟨.keep (.node hr hds),?_,fun i => PEmpty.elim i,fun ⟨i⟩ => i.elim,trivial⟩
      simp [RTG.Cut.holeCount,Term.bigLeaves,show ¬ T<(Term.node f cs).nodes from ht]

theorem RTG.Cut.shorter_fullySensitive {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {q : Q} {t : Term S} (c : g.Cut q t) [DecidableEq c.holes]
    (hm : g.TypedMinimal a q t) (s : c.holes → Term S)
    (hs : ∀ i, g.Derives (c.focus i).1 (s i))
    (hsmall : ∀ i, (s i).nodes < (c.focus i).2.nodes) :
    FullySensitive a c.toLinear (fun i => (c.focus i).2.eval a) (fun i => (s i).eval a) := by
  intro U hU he
  let o (i : c.holes) := (c.focus i).2
  let w := switchAt U o s
  have hw : g.Derives q (c.plug w) := c.plug_derives w (by
    intro i
    by_cases hi : i∈U
    · simpa [w,switchAt,hi] using hs i
    · simpa [w,switchAt,o,hi] using c.focus_derives i)
  have hlt : (c.plug w).nodes < (c.plug o).nodes := by
    apply c.nodes_plug_lt
    · intro i
      by_cases hi : i∈U
      · simpa [w,switchAt,hi] using (hsmall i).le
      · simp [w,switchAt,hi]
    · obtain ⟨i,hi⟩ := hU
      exact ⟨i,by simpa [w,switchAt,hi] using hsmall i⟩
  have hx : (c.plug w).eval a = (c.plug o).eval a := by
    rw [c.eval_plug,c.eval_plug]
    convert he using 2
    funext i
    by_cases hi : i∈U <;> simp [w,o,switchAt,hi]
  have ho : c.plug o=t := c.plug_original
  rw [ho] at hlt hx
  exact (Nat.not_le_of_lt hlt) (hm _ hw hx)

theorem RTG.layer_frontier_below {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {ρ : A → Nat} {q : Q} {t : Term S} {T k κ r θ : Nat}
    (had : RankAdmissible a ρ) (hd : g.Derives q t) (hm : g.TypedMinimal a q t)
    (hk : ρ (t.eval a)=k) (hθ : 1+r*θ ≤ T) (hrpos : 1≤r)
    (hord : ∀ q, ∃ t, g.Derives q t ∧ t.nodes≤θ)
    (hlo : ∀ q t, g.Derives q t → g.TypedMinimal a q t → ρ (t.eval a)<k → t.nodes≤T)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f≤r)
    (hcan : LayerCancellationBound a ρ k κ) : t.bigLeaves T < κ := by
  classical
  have ht : θ ≤ T := by
    have hh : θ ≤ r*θ := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right θ hrpos
    omega
  have hordT (q : Q) : ∃ t, g.Derives q t ∧ t.nodes≤T := by
    obtain ⟨u,hu,hs⟩ := hord q
    exact ⟨u,hu,hs.trans ht⟩
  obtain ⟨c,hc,hb,_,htrace⟩ := g.ranked_frontier_cut had hd hm (fun _ => hk) hordT hlo
  letI := c.finiteHoles
  have hb' (i : c.holes) : 2≤(c.focus i).2.nodes := by have := (hb i).1; omega
  choose s hs hleaf hsize using fun i : c.holes =>
    g.nonleaf_shortening (c.focus_derives i) (hb' i) hord hr
  have hfull := c.shorter_fullySensitive hm s hs (fun i => ((hsize i).trans hθ).trans_lt (hb i).1)
  by_contra! hh
  have hcard : κ≤Fintype.card c.holes := by rw [c.card_holes,hc]; exact hh
  exact hcan _ c.toLinear _ _ htrace (fun i => ⟨_,hb' i,rfl⟩)
    (fun i => ⟨_,hleaf i,rfl⟩) hcard hfull

def layerRecurrence (κ : Nat → Nat) (μ r θ : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let T := 1+r*max θ (layerRecurrence κ μ r θ k)
    T+(κ k-1)*μ*(1+(r-1)*T)

theorem layerRecurrence_mono (κ : Nat → Nat) (μ r θ : Nat) (hr : 1≤r) :
    Monotone (layerRecurrence κ μ r θ) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [layerRecurrence]
  have hh := Nat.mul_le_mul_right (max θ (layerRecurrence κ μ r θ k)) hr
  simp only [Nat.one_mul] at hh
  have he := le_max_right θ (layerRecurrence κ μ r θ k)
  omega

theorem RTG.typedThickness_of_layered {S : Signature.{0}} {A Q : Type}
    [Fintype A] [Fintype Q] (g : RTG S Q) (a : Algebra S A) (ρ : A → Nat) (κ : Nat → Nat)
    (K r : Nat) (hK : ∀ p, ρ p≤K) (had : RankAdmissible a ρ)
    (hc : ∀ k, LayerCancellationBound a ρ k (κ k))
    (hp : ∀ q, g.productive q) (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    g.typedThickness a ≤ layerRecurrence κ (g.realizedPairs a).card r g.ordinaryThickness (K+1) := by
  classical
  let μ := (g.realizedPairs a).card
  let θ := g.ordinaryThickness
  by_cases hz : r=0
  · unfold RTG.typedThickness
    apply Finset.sup_le
    intro p hm
    obtain ⟨t,⟨ht,_⟩,hs,_⟩ := minimumSize_attains ((g.mem_realizedPairs a p).mp hm)
    rw [←hs,g.nodes_of_nullary_derivation ht (hz ▸ hr),layerRecurrence]
    omega
  have hrpos : 1≤r := by omega
  have hmono := layerRecurrence_mono κ μ r θ hrpos
  have hord (q : Q) : ∃ u, g.Derives q u ∧ u.nodes≤θ :=
    g.ordinaryThickness_attains q (hp q)
  have each (k : Nat) : ∀ q t, g.Derives q t → g.TypedMinimal a q t →
      ρ (t.eval a)=k → t.nodes≤layerRecurrence κ μ r θ (k+1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q t hd hm hk
      let T := 1+r*max θ (layerRecurrence κ μ r θ k)
      have hlo (q' : Q) (t' : Term S) (hd' : g.Derives q' t') (hm' : g.TypedMinimal a q' t')
          (hrt : ρ (t'.eval a)<k) : t'.nodes≤T := by
        have hh := (ih _ hrt q' t' hd' hm' rfl).trans (hmono (by omega : ρ (t'.eval a)+1≤k))
        have hT := Nat.mul_le_mul_right (max θ (layerRecurrence κ μ r θ k)) hrpos
        simp only [Nat.one_mul] at hT
        exact hh.trans ((le_max_right _ _).trans (hT.trans (Nat.le_add_left _ _)))
      have hsmall : 1+r*θ ≤ T := Nat.add_le_add_left (Nat.mul_le_mul_left r (le_max_left _ _)) _
      have hw := g.layer_frontier_below had hd hm hk hsmall hrpos hord hlo hr (hc k)
      have hb := g.typedMinimal_nodes_bound (threshold := T) hd hm hrpos hr
      exact hb.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show t.bigLeaves T≤κ k-1 by omega))) _)
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hm
  obtain ⟨t,⟨ht,he⟩,hs,hmin⟩ := minimumSize_attains ((g.mem_realizedPairs a p).mp hm)
  have mm : g.TypedMinimal a p.1 t := fun u hu hv => hmin _ ⟨hu,hv.trans he⟩
  rw [←hs]
  exact (each _ _ _ ht mm rfl).trans (hmono (Nat.succ_le_succ (hK _)))

end P10
