import P10.WordCancellation

namespace P10
open scoped BigOperators

theorem LinearContext.neutral_switch {S : Signature.{0}} {G : Type*} [Group G]
    {a : Algebra S G} (w : WordObserver a) (hw : w.Linear)
    {H : Type} [Fintype H] [DecidableEq H] (c : LinearContext S H) (p p' : H → G)
    {κ : Nat} (hκ : ZeroProductBound G κ) (hc : κ ≤ Fintype.card H) :
    ∃ U : Finset H, U.Nonempty ∧ c.value a (switchAt U p p') = c.value a p := by
  have hlin : ∀ i : H, (c.flatten w).letters.count i = 1 := by
    intro i
    have he : ‹DecidableEq H› = Classical.decEq H := Subsingleton.elim _ _
    cases he
    exact c.flatten_linear w hw i
  obtain ⟨U, hU, he⟩ := (c.flatten w).exists_neutral_switch hlin p p' hκ hc
  exact ⟨U,hU,by simpa only [c.value_flatten w] using he⟩

theorem RTG.frontier_below_word_cancel {S : Signature.{0}} {Q G : Type} [Group G]
    {g : RTG S Q} {a : Algebra S G} (w : WordObserver a) (hw : w.Linear)
    {q : Q} {t : Term S} {θ κ : Nat}
    (hd : g.Derives q t) (hmin : g.TypedMinimal a q t)
    (hord : ∀ q, ∃ u, g.Derives q u ∧ u.nodes ≤ θ)
    (hκ : ZeroProductBound G κ) : t.bigLeaves θ < κ := by
  classical
  obtain ⟨c, hc, hb⟩ := g.frontier_cut hd θ
  letI := c.finiteHoles
  by_contra! hmany
  choose b hbd hbs using fun i : c.holes => hord (c.focus i).1
  let o : c.holes → Term S := fun i => (c.focus i).2
  let p : c.holes → G := fun i => (o i).eval a
  let p' : c.holes → G := fun i => (b i).eval a
  have hcard : κ ≤ Fintype.card c.holes := by rw [c.card_holes, hc]; exact hmany
  obtain ⟨U,hU,he⟩ := c.toLinear.neutral_switch w hw p p' hκ hcard
  let v : c.holes → Term S := switchAt U o b
  have hv : g.Derives q (c.plug v) := c.plug_derives v (by
    intro i
    by_cases h : i ∈ U
    · simpa [v,switchAt,h] using hbd i
    · simpa [v,switchAt,h,o] using c.focus_derives i)
  have hsmall (i : c.holes) : (b i).nodes < (o i).nodes := (hbs i).trans_lt (hb i).1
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

theorem RTG.typedThickness_linear_group_bound {S : Signature.{0}} {Q G : Type}
    [Fintype Q] [Fintype G] [Group G] (g : RTG S Q) (a : Algebra S G)
    (w : WordObserver a) (hw : w.Linear) (r κ : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hκ : ZeroProductBound G κ) :
    let θ := g.ordinaryThickness
    g.typedThickness a ≤ θ + (κ-1)*(g.realizedPairs a).card*(1+(r-1)*θ) := by
  intro θ
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hm
  have hreal := (g.mem_realizedPairs a p).mp hm
  obtain ⟨t,⟨ht,he⟩,hs,hmin⟩ := minimumSize_attains hreal
  rw [← hs]
  have hord := fun q => g.ordinaryThickness_attains q (hp q)
  by_cases hzero : r = 0
  · have hsize : t.nodes = 1 := g.nodes_of_nullary_derivation ht
      (fun q f qs hf => hzero ▸ hr q f qs hf)
    obtain ⟨u,_,hu⟩ := hord p.1
    have hpos := u.nodes_pos
    change u.nodes ≤ θ at hu
    omega
  · have hminimal : g.TypedMinimal a p.1 t :=
      fun u hu hv => hmin u ⟨hu,hv.trans he⟩
    have hb := g.typedMinimal_nodes_bound (threshold := θ) ht hminimal (by omega) hr
    have hk := g.frontier_below_word_cancel w hw ht hminimal hord hκ
    have hle : t.bigLeaves θ ≤ κ-1 := by dsimp only [θ]; omega
    exact hb.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _)

theorem RTG.typedThickness_linear_finite_group {S : Signature.{0}} {Q G : Type}
    [Fintype Q] [Fintype G] [Group G] (g : RTG S Q) (a : Algebra S G)
    (w : WordObserver a) (hw : w.Linear) (r : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    let θ := g.ordinaryThickness
    g.typedThickness a ≤ θ + (Fintype.card G-1)*(g.realizedPairs a).card*(1+(r-1)*θ) :=
  g.typedThickness_linear_group_bound a w hw r _ hp hr (group_card_zeroProductBound G)

theorem RTG.typedThickness_linear_finite_abelian_group {S : Signature.{0}} {Q G : Type}
    [Fintype Q] [Fintype G] [CommGroup G] (g : RTG S Q) (a : Algebra S G)
    (w : WordObserver a) (hw : w.Linear) (r : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    let θ := g.ordinaryThickness
    g.typedThickness a ≤ θ + (davenport G-1)*(g.realizedPairs a).card*(1+(r-1)*θ) :=
  g.typedThickness_linear_group_bound a w hw r _ hp hr (davenport_spec G)

theorem RTG.realizedPairs_card_le {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) :
    (g.realizedPairs a).card ≤ Fintype.card Q * Fintype.card A := by
  classical
  have h := Finset.card_le_card (Finset.subset_univ (g.realizedPairs a))
  simpa [Fintype.card_prod] using h

theorem RTG.linear_group_two_inequalities {S : Signature.{0}} {Q G : Type}
    [Fintype Q] [Fintype G] [Group G] (g : RTG S Q) (a : Algebra S G)
    (w : WordObserver a) (hw : w.Linear) (r κ : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hκ : ZeroProductBound G κ) (hle : κ ≤ Fintype.card G) :
    let θ := g.ordinaryThickness
    let B := θ + (κ-1)*(g.realizedPairs a).card*(1+(r-1)*θ)
    g.typedThickness a ≤ B ∧
      B ≤ θ + (Fintype.card G-1)*(Fintype.card Q * Fintype.card G)*(1+r*θ) := by
  intro θ B
  refine ⟨g.typedThickness_linear_group_bound a w hw r κ hp hr hκ, ?_⟩
  exact Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le_sub_right hle 1) (g.realizedPairs_card_le a))
      (Nat.add_le_add_left (Nat.mul_le_mul_right θ (Nat.sub_le r 1)) 1)) θ

end P10
