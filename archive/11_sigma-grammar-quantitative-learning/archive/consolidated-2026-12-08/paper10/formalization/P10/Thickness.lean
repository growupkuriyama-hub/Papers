import P10.Cancellation
import Mathlib.Data.Finset.Lattice.Fold

namespace P10

noncomputable def minimumSize {S : Signature.{0}} (P : Term S → Prop) : Nat :=
  open Classical in
  if h : ∃ n, ∃ t, P t ∧ t.nodes = n then Nat.find h else 0

theorem minimumSize_attains {S : Signature.{0}} {P : Term S → Prop}
    (h : ∃ t, P t) :
    ∃ t, P t ∧ t.nodes = minimumSize P ∧
      ∀ u, P u → t.nodes ≤ u.nodes := by
  classical
  obtain ⟨t0,ht0⟩ := h
  have hn : ∃ n, ∃ t, P t ∧ t.nodes = n := ⟨t0.nodes,t0,ht0,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec hn
  refine ⟨t,ht,?_,?_⟩
  · simpa [minimumSize, hn] using he
  · intro u hu
    rw [he]
    exact Nat.find_min' hn ⟨u,hu,rfl⟩

noncomputable def RTG.ordinaryThickness {S : Signature.{0}} {Q : Type} [Fintype Q]
    (g : RTG S Q) : Nat :=
  Finset.univ.sup fun q => minimumSize (g.Derives q)

noncomputable def RTG.typedThickness {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) : Nat :=
  (g.realizedPairs a).sup fun x => minimumSize (fun t => g.Derives x.1 t ∧ t.eval a = x.2)

theorem RTG.ordinaryThickness_attains {S : Signature.{0}} {Q : Type} [Fintype Q]
    (g : RTG S Q) (q : Q) (hp : g.productive q) :
    ∃ t, g.Derives q t ∧ t.nodes ≤ g.ordinaryThickness := by
  obtain ⟨t,hd,he,_⟩ := minimumSize_attains hp
  exact ⟨t,hd,he ▸ Finset.le_sup (f := fun q => minimumSize (g.Derives q)) (Finset.mem_univ q)⟩

theorem RTG.nodes_of_nullary_derivation {S : Signature.{0}} {Q : Type}
    {g : RTG S Q} {q : Q} {t : Term S} (hd : g.Derives q t)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ 0) : t.nodes = 1 := by
  cases hd with
  | @node q f qs cs hf hcs =>
    rw [Term.nodes_node]
    have hz : (∑ i, (cs i).nodes) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hn := hr q f qs hf
      have hj := i.isLt
      omega
    simp [hz]

-- The positive threshold formulation of finite κ_D is equivalent to
-- taking one plus the supremum of fully sensitive hole counts: a natural
-- number κ bounds the test iff every such count is strictly below κ.
noncomputable def cancellationNumber {S : Signature.{0}} (a : Algebra S A)
    (h : ∃ κ, 1 ≤ κ ∧ CancellationBound a κ) : Nat :=
  open Classical in Nat.find h

theorem cancellationNumber_spec {S : Signature.{0}} (a : Algebra S A)
    (h : ∃ κ, 1 ≤ κ ∧ CancellationBound a κ) :
    1 ≤ cancellationNumber a h ∧ CancellationBound a (cancellationNumber a h) := by
  classical
  exact Nat.find_spec h

theorem cancellationNumber_le {S : Signature.{0}} (a : Algebra S A)
    (h : ∃ κ, 1 ≤ κ ∧ CancellationBound a κ) {k : Nat}
    (hp : 1 ≤ k) (hk : CancellationBound a k) :
    cancellationNumber a h ≤ k := by
  classical
  exact Nat.find_min' h ⟨hp,hk⟩

theorem RTG.typedThickness_of_cancellation {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (r κ : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hc : CancellationBound a κ) :
    let T := 1+r*g.ordinaryThickness
    g.typedThickness a ≤ T + (κ-1)*(g.realizedPairs a).card*(1+(r-1)*T) := by
  intro T
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hm
  have hreal := (g.mem_realizedPairs a p).mp hm
  obtain ⟨t,⟨ht,he⟩,hs,hmin⟩ := minimumSize_attains hreal
  rw [← hs]
  by_cases hzero : r = 0
  · have hsize : t.nodes = 1 := g.nodes_of_nullary_derivation ht
      (fun q f qs hf => hzero ▸ hr q f qs hf)
    rw [hsize]
    dsimp only [T]
    omega
  · exact g.cancellation_size_bound ht
      (fun u hu hv => hmin u ⟨hu,hv.trans he⟩)
      (by omega) (fun q => g.ordinaryThickness_attains q (hp q)) hr hc

theorem RTG.typedThickness_finite_cancellation {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (r : Nat)
    (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (h : ∃ κ, 1 ≤ κ ∧ CancellationBound a κ) :
    let T := 1+r*g.ordinaryThickness
    g.typedThickness a ≤ T + (cancellationNumber a h-1)*
      (g.realizedPairs a).card*(1+(r-1)*T) :=
  g.typedThickness_of_cancellation a r _ hp hr (cancellationNumber_spec a h).2

def sensitiveCounts {S : Signature.{0}} (a : Algebra S A) : Set Nat :=
  fun n => ∃ (H : Type) (hf : Fintype H) (hd : DecidableEq H)
    (c : LinearContext S H) (p p' : H → A),
    @Fintype.card H hf = n ∧ 0 < n ∧
    (∀ i, NonleafValues a (p i)) ∧ (∀ i, NonleafValues a (p' i)) ∧
    letI := hd; FullySensitive a c p p'

theorem cancellationBound_iff_counts {S : Signature.{0}} (a : Algebra S A)
    {κ : Nat} (hp : 1 ≤ κ) :
    CancellationBound a κ ↔ ∀ n ∈ sensitiveCounts a, n < κ := by
  constructor
  · rintro h n ⟨H,hf,hd,c,p,p',he,hn,hp0,hp1,hs⟩
    letI := hf
    letI := hd
    by_contra! hnot
    exact h H c p p' hp0 hp1 (he ▸ hnot) hs
  · intro h H hf hd c p p' hp0 hp1 hκ hs
    have hm : Fintype.card H ∈ sensitiveCounts a :=
      ⟨H,hf,hd,c,p,p',rfl,lt_of_lt_of_le (by omega) hκ,hp0,hp1,hs⟩
    exact (Nat.not_lt_of_ge hκ) (h _ hm)

theorem cancellationNumber_isGreatest {S : Signature.{0}} (a : Algebra S A)
    (h : ∃ κ, 1 ≤ κ ∧ CancellationBound a κ) :
    IsGreatest (insert 0 (sensitiveCounts a)) (cancellationNumber a h - 1) := by
  let k := cancellationNumber a h
  obtain ⟨hk,hkc⟩ := cancellationNumber_spec a h
  change 1 ≤ k at hk
  have hbound := (cancellationBound_iff_counts a hk).mp hkc
  constructor
  · by_cases h1 : k = 1
    · change k-1 ∈ insert 0 (sensitiveCounts a)
      simp [h1]
    · by_contra hn
      have hbad : k ≤ k-1 := cancellationNumber_le a h (by omega)
        ((cancellationBound_iff_counts a (show 1 ≤ k-1 by omega)).mpr (by
          intro n hn'
          have hb := hbound n hn'
          have he : n ≠ k-1 := by
            intro hh
            exact hn (Set.mem_insert_of_mem 0 (hh ▸ hn'))
          omega))
      omega
  · intro n hn
    rcases Set.mem_insert_iff.mp hn with rfl | hn'
    · exact Nat.zero_le _
    · have ht := hbound n hn'
      omega

end P10
