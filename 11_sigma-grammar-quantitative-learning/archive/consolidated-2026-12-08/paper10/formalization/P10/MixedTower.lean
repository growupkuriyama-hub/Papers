import P10.CancellativeLayer

namespace P10

inductive MixedTower (S : Signature.{0}) (s : Nat) :
    (A : Type) → Algebra S A → Nat → Prop
  | top {A : Type} {a : Algebra S A} (h : Subsingleton A) : MixedTower S s A a 0
  | layer {A : Type} {a : Algebra S A} {j : Nat} (e : ObserverCongruence a)
      (h : e.SequentialAbelian ∨ e.Cancellative)
      (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s)
      (tail : MixedTower S s (Quotient e.eqv) e.quotAlg j) :
      MixedTower S s A a (j+1)

theorem CongruenceCancellationBound.mono {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {e : ObserverCongruence a} {κ K : Nat}
    (h : CongruenceCancellationBound e κ) (hle : κ ≤ K) :
    CongruenceCancellationBound e K :=
  fun H _ _ c p p' hleaf heq hi => h H c p p' hleaf heq (hle.trans hi)

theorem RTG.typedThickness_mixedTower {S : Signature.{0}} {Q A : Type}
    [Fintype Q] (g : RTG S Q) (a : Algebra S A)
    (r s m j : Nat) (tower : MixedTower S s A a j)
    (hr : ∀ f, S.arity f ≤ r) (hrpos : 1 ≤ r) :
    ∀ [Fintype A], Fintype.card A ≤ m →
    g.typedThickness a ≤
      towerBudget r (max s (1+r^(s-2))) (Fintype.card Q*m) g.ordinaryThickness j := by
  induction tower with
  | top h =>
    intro ia _
    letI := h
    exact g.typedThickness_subsingleton _
  | @layer A a j e hc hs tail ih =>
    intro ia hm
    classical
    letI : Finite (Quotient e.eqv) := Finite.of_surjective e.toQuot e.toQuot_surjective
    letI := Fintype.ofFinite (Quotient e.eqv)
    let κ := max s (1+r^(s-2))
    have hb : Fintype.card (Quotient e.eqv) ≤ m :=
      (Fintype.card_le_of_surjective e.toQuot e.toQuot_surjective).trans hm
    let T := towerBudget r κ (Fintype.card Q*m) g.ordinaryThickness j
    have hκ : CongruenceCancellationBound e κ := hc.elim
      (fun h => (e.sequentialAbelian_cancellation h s hs).mono (le_max_left _ _))
      (fun h => (e.cancellative_cancellation h r s hr hrpos hs).mono (le_max_right _ _))
    have hb' := g.typedThickness_of_congruence a e r κ T (fun _ f _ _ => hr f) (ih hb) hκ
    have hμ := (g.realizedPairs_card_le a).trans (Nat.mul_le_mul_left _ hm)
    exact hb'.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hμ)) _)

end P10
