import P10.Sequential
import P10.GroupThickness
import Mathlib.Tactic.Ring

namespace P10

theorem ObserverCongruence.toQuot_surjective {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) : Function.Surjective e.toQuot :=
  fun q => ⟨q.out,Quotient.out_eq q⟩

inductive SequentialTower (S : Signature.{0}) (s : Nat) :
    (A : Type) → Algebra S A → Nat → Prop
  | top {A : Type} {a : Algebra S A} (h : Subsingleton A) : SequentialTower S s A a 0
  | layer {A : Type} {a : Algebra S A} {j : Nat} (e : ObserverCongruence a)
      (h : e.SequentialAbelian) (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s)
      (tail : SequentialTower S s (Quotient e.eqv) e.quotAlg j) :
      SequentialTower S s A a (j+1)

def towerBudget (r s M θ : Nat) : Nat → Nat
  | 0 => θ
  | j+1 =>
    let T := towerBudget r s M θ j
    T+(s-1)*M*(1+(r-1)*T)

theorem RTG.typedThickness_subsingleton {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] [Subsingleton A] (g : RTG S Q) (a : Algebra S A) :
    g.typedThickness a ≤ g.ordinaryThickness := by
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hp
  have ⟨t,ht,_⟩ := (g.mem_realizedPairs a p).mp hp
  obtain ⟨u,hu,hs⟩ := g.ordinaryThickness_attains p.1 ⟨t,ht⟩
  have hue : u.eval a = p.2 := Subsingleton.elim _ _
  obtain ⟨w,_,hw,hmin⟩ := minimumSize_attains (show ∃ w, g.Derives p.1 w ∧ w.eval a = p.2 from
    ⟨u,hu,hue⟩)
  exact hw ▸ (hmin u ⟨hu,hue⟩).trans hs

theorem RTG.typedThickness_sequentialTower {S : Signature.{0}} {Q A : Type}
    [Fintype Q] (g : RTG S Q) (a : Algebra S A)
    (r s m j : Nat) (tower : SequentialTower S s A a j)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    ∀ [Fintype A], Fintype.card A ≤ m →
    g.typedThickness a ≤ towerBudget r s (Fintype.card Q*m) g.ordinaryThickness j := by
  induction tower with
  | top h =>
    intro ia _
    letI := h
    exact g.typedThickness_subsingleton _
  | @layer A a j e h hs tower ih =>
    intro ia hm
    classical
    letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
    letI := Fintype.ofFinite (Quotient e.eqv)
    have hb : Fintype.card (Quotient e.eqv) ≤ m :=
      (Fintype.card_le_of_surjective e.toQuot e.toQuot_surjective).trans hm
    have ht := ih hb
    let T := towerBudget r s (Fintype.card Q*m) g.ordinaryThickness j
    have hs' := g.typedThickness_sequentialAbelian _ e r s T hr ht h hs
    have hμ := (g.realizedPairs_card_le a).trans (Nat.mul_le_mul_left _ hm)
    exact hs'.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hμ)) _)

theorem towerBudget_succ_le (r s M θ j : Nat) (hr : 1 ≤ r) :
    towerBudget r s M θ j+1 ≤ (1+(s-1)*M*r)^j*(θ+1) := by
  induction j with
  | zero => simp [towerBudget]
  | succ j ih =>
    let T := towerBudget r s M θ j
    let k := (s-1)*M
    have hu : 1+(r-1)*T ≤ r*(T+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have hh := Nat.mul_le_mul_right T (Nat.sub_le r 1)
      omega
    calc
      _ = T+1+k*(1+(r-1)*T) := by simp only [towerBudget,T,k]; omega
      _ ≤ T+1+k*(r*(T+1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
      _ = (1+k*r)*(T+1) := by ring
      _ ≤ (1+k*r)*((1+k*r)^j*(θ+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; dsimp only [k]; ring

theorem RTG.typedThickness_rank_zero {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] [Nonempty Q] (g : RTG S Q) (a : Algebra S A)
    (hp : ∀ q, g.productive q) (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ 0) :
    g.ordinaryThickness = 1 ∧ g.typedThickness a = 1 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨t,ht⟩ := hp q
  have hmin (P : Term S → Prop) (h : ∃ t, P t)
      (all : ∀ t, P t → t.nodes = 1) : minimumSize P = 1 := by
    obtain ⟨u,hu,he,_⟩ := minimumSize_attains h
    exact he.symm.trans (all u hu)
  have hOrd (q' : Q) : minimumSize (g.Derives q') = 1 :=
    hmin _ (hp q') (fun _ ht => g.nodes_of_nullary_derivation ht hr)
  have hTyped (p : Q × A) (hp : p ∈ g.realizedPairs a) :
      minimumSize (fun t => g.Derives p.1 t ∧ t.eval a = p.2) = 1 :=
    hmin _ ((g.mem_realizedPairs a p).mp hp) (fun _ hu => g.nodes_of_nullary_derivation hu.1 hr)
  constructor
  · unfold RTG.ordinaryThickness
    exact le_antisymm (Finset.sup_le fun q' _ => (hOrd q').le)
      ((hOrd q).symm ▸ Finset.le_sup (f := fun q' => minimumSize (g.Derives q')) (Finset.mem_univ q))
  · unfold RTG.typedThickness
    let p := (q,t.eval a)
    have hm : p ∈ g.realizedPairs a := (g.mem_realizedPairs a p).mpr ⟨t,ht,rfl⟩
    apply le_antisymm (Finset.sup_le fun x hx => (hTyped x hx).le)
    rw [← hTyped p hm]
    exact Finset.le_sup (f := fun p : Q × A =>
      minimumSize (fun t => g.Derives p.1 t ∧ t.eval a = p.2)) hm

end P10
