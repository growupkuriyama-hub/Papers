import P10.SwitchSets
import Mathlib.Data.Fintype.Sigma

namespace P10
open scoped BigOperators

def ObserverCongruence.Cancellative {S : Signature.{0}} {A : Type} {a : Algebra S A}
    (e : ObserverCongruence a) : Prop :=
  ∀ f (i : Fin (S.arity f)) (w : Fin (S.arity f) → A) (x y : A),
    e.eqv.r x y → a.op f (Function.update w i x) = a.op f (Function.update w i y) → x=y

noncomputable def LinearContext.holeFintype {S : Signature.{0}} {H : Type} :
    LinearContext S H → Fintype H
  | .ground _ => inferInstance
  | .hole => inferInstance
  | .fork _ cs =>
    letI := fun i => (cs i).holeFintype
    inferInstance

theorem nat_card_sigma_finite {I : Type} [Fintype I] (H : I → Type) [∀ i, Fintype (H i)] :
    Nat.card (Sigma H) = ∑ i, Nat.card (H i) := by
  simp [Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem LinearContext.cancellative_holes_bound {S : Signature.{0}} {H A : Type}
    [Fintype A] (c : LinearContext S H) {a : Algebra S A} (e : ObserverCongruence a)
    (hc : e.Cancellative) (r : Nat) (hr : ∀ f, S.arity f ≤ r) (hrpos : 1 ≤ r)
    (p p' : H → A) (hclass : ∀ i, e.eqv.r (p i) (p' i))
    (hfull : c.BoolSensitive a p p') (s : Nat)
    (hs : (c.outputSet a p p').card ≤ s) :
    Nat.card H ≤ r^(s-2) := by
  classical
  induction c generalizing s with
  | ground => simp
  | hole => simpa using (Nat.pow_pos (n := s-2) (by omega : 0 < r))
  | @fork f H cs ih =>
    letI : ∀ i, Fintype (H i) := fun i => (cs i).holeFintype
    let childBase (i : Fin (S.arity f)) (k : H i) := p ⟨i,k⟩
    let childAlt (i : Fin (S.arity f)) (k : H i) := p' ⟨i,k⟩
    let Xs (i : Fin (S.arity f)) := (cs i).outputSet a (childBase i) (childAlt i)
    let b (i : Fin (S.arity f)) := (cs i).value a (childBase i)
    have hmem (i) : b i ∈ Xs i := (cs i).base_mem_outputSet a _ _
    have hcs (i) : ∀ k, e.eqv.r (childBase i k) (childAlt i k) := fun k => hclass ⟨i,k⟩
    have hch (i) : (cs i).BoolSensitive a (childBase i) (childAlt i) :=
      LinearContext.fork_sensitive_child a cs p p' hfull i
    have hinj (i) (w : Fin (S.arity f) → A) :
        Set.InjOn (fun x => a.op f (Function.update w i x)) (Xs i : Set A) := by
      intro x hx y hy he
      have hx' := (cs i).outputSet_class e (childBase i) (childAlt i) (hcs i) x hx
      have hy' := (cs i).outputSet_class e (childBase i) (childAlt i) (hcs i) y hy
      exact hc f i w x y (e.eqv.trans (e.eqv.symm hx') hy') he
    have hsep (v : Fin (S.arity f) → A) (hv : ∀ i, v i ∈ Xs i)
        (he : a.op f v = a.op f b) : v=b :=
      LinearContext.fork_output_unique_base a cs p p' hfull _ hv he
    have hroot : (forkValues (a.op f) Xs).card ≤ s := by
      exact (congrArg Finset.card (LinearContext.outputSet_fork a cs p p')).symm ▸ hs
    have hle (i) : (Xs i).card ≤ s :=
      (forkValues_card_child _ _ i b hmem (hinj i b)).trans hroot
    have htwo (i) (hi : Nonempty (H i)) : 2 ≤ (Xs i).card :=
      (cs i).outputSet_card_two a _ _ (hch i) hi.some
    have hy (j) (hj : Nonempty (H j)) : ∃ z ∈ Xs j, z ≠ b j := by
      by_contra hn
      push_neg at hn
      have hsmall : Xs j ⊆ {b j} := fun x hx => Finset.mem_singleton.mpr (hn x hx)
      have he := Finset.card_le_card hsmall
      rw [Finset.card_singleton] at he
      have ht := htwo j hj
      omega
    have hgrow (i j) (hij : i ≠ j) (hj : Nonempty (H j)) : (Xs i).card < s := by
      obtain ⟨z,hz,hne⟩ := hy j hj
      exact (forkValues_card_child_strict (a.op f) Xs i j hij b hmem z hz hne
        (fun w _ => hinj i w) hsep).trans_le hroot
    rw [nat_card_sigma_finite]
    by_cases hmany : ∃ i j, i ≠ j ∧ Nonempty (H i) ∧ Nonempty (H j)
    · obtain ⟨i,j,hij,hi,hj⟩ := hmany
      have hs3 : 3 ≤ s := by have := (htwo i hi).trans_lt (hgrow i j hij hj); omega
      have hbound (k : Fin (S.arity f)) : Nat.card (H k) ≤ r^(s-1-2) := by
        by_cases hk : Nonempty (H k)
        · have hs' : (Xs k).card ≤ s-1 := by
            by_cases hki : k=i
            · subst k
              exact Nat.le_pred_of_lt (hgrow i j hij hj)
            · exact Nat.le_pred_of_lt (hgrow k i hki hi)
          exact ih k _ _ (hcs k) (hch k) (s-1) hs'
        · exact ((Finite.card_eq_zero_iff (α := H k)).mpr (not_nonempty_iff.mp hk)).symm ▸ Nat.zero_le _
      calc
        _ ≤ ∑ _ : Fin (S.arity f), r^(s-1-2) := Finset.sum_le_sum (fun k _ => hbound k)
        _ = S.arity f * r^(s-1-2) := by simp
        _ ≤ r*r^(s-1-2) := Nat.mul_le_mul_right _ (hr f)
        _ = _ := by rw [show s-2 = (s-1-2)+1 by omega, Nat.pow_succ, Nat.mul_comm]
    · by_cases hone : ∃ i, Nonempty (H i)
      · obtain ⟨i,hi⟩ := hone
        have hzero (j : Fin (S.arity f)) (hji : j ≠ i) : Nat.card (H j) = 0 :=
          (Finite.card_eq_zero_iff (α := H j)).mpr (not_nonempty_iff.mp (fun hj => hmany ⟨j,i,hji,hj,hi⟩))
        rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj)
          (fun hm => False.elim (hm (Finset.mem_univ i)))]
        exact ih i _ _ (hcs i) (hch i) s (hle i)
      · have hz : (∑ i : Fin (S.arity f), Nat.card (H i)) = 0 :=
          Finset.sum_eq_zero (fun j _ =>
            (Finite.card_eq_zero_iff (α := H j)).mpr (not_nonempty_iff.mp (fun h => hone ⟨j,h⟩)))
        rw [hz]
        exact Nat.zero_le _

theorem ObserverCongruence.cancellative_cancellation {S : Signature.{0}} {A : Type}
    [Fintype A] {a : Algebra S A} (e : ObserverCongruence a)
    (hc : e.Cancellative) (r s : Nat) (hr : ∀ f, S.arity f ≤ r) (hrpos : 1 ≤ r)
    (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s) :
    CongruenceCancellationBound e (1+r^(s-2)) := by
  intro H fH dH c p p' _ hclass hsize hfull
  have hs' := (c.outputSet_class_bound e p p' hclass).trans (hs (c.value a p))
  have hh := c.cancellative_holes_bound e hc r hr hrpos p p' hclass
    (c.boolSensitive_of_full a p p' hfull) s hs'
  rw [Nat.card_eq_fintype_card] at hh
  omega

theorem RTG.typedThickness_cancellative_layer {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A)
    (e : ObserverCongruence a) [Fintype (Quotient e.eqv)]
    (r s T : Nat) (hr : ∀ f, S.arity f ≤ r) (hrpos : 1 ≤ r)
    (hT : g.typedThickness e.quotAlg ≤ T) (hc : e.Cancellative)
    (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s) :
    g.typedThickness a ≤ T+r^(s-2)*(g.realizedPairs a).card*(1+(r-1)*T) := by
  have hh := g.typedThickness_of_congruence a e r _ T
    (fun _ f _ _ => hr f) hT (e.cancellative_cancellation hc r s hr hrpos hs)
  simpa only [Nat.add_comm 1, Nat.add_sub_cancel] using hh

def ObserverCongruence.total {S : Signature.{0}} {A : Type} (a : Algebra S A) :
    ObserverCongruence a :=
  ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩,
    fun _ _ _ _ => trivial⟩

theorem injective_translations_cancellation {S : Signature.{0}} {A : Type} [Fintype A]
    (a : Algebra S A) (r : Nat) (hr : ∀ f, S.arity f ≤ r) (hp : 1 ≤ r)
    (hinj : ∀ f (i : Fin (S.arity f)) (w : Fin (S.arity f) → A),
      Function.Injective (fun x => a.op f (Function.update w i x))) :
    CancellationBound a (1+r^(Fintype.card A-2)) := by
  let e := ObserverCongruence.total a
  have hc : e.Cancellative := fun f i w _ _ _ he => hinj f i w he
  have hs (p : A) : Nat.card {q : A // e.eqv.r p q} ≤ Fintype.card A := by
    have hh := Finite.card_le_of_injective (fun (x : {q : A // e.eqv.r p q}) => x.val)
      (fun _ _ h => Subtype.ext h)
    rwa [Nat.card_eq_fintype_card (α := A)] at hh
  intro H hH hD c p p' hleaf _ hcard
  exact e.cancellative_cancellation hc r _ hr hp hs H c p p' hleaf (fun _ => trivial) hcard

theorem RTG.typedThickness_injective_translations {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (r : Nat)
    (hprod : ∀ q, g.productive q) (hr : ∀ f, S.arity f ≤ r) (hp : 1 ≤ r)
    (hinj : ∀ f (i : Fin (S.arity f)) (w : Fin (S.arity f) → A),
      Function.Injective (fun x => a.op f (Function.update w i x))) :
    let T := 1+r*g.ordinaryThickness
    g.typedThickness a ≤ T+r^(Fintype.card A-2)*(g.realizedPairs a).card*(1+(r-1)*T) := by
  have hh := g.typedThickness_of_cancellation a r _ hprod (fun _ f _ _ => hr f)
    (injective_translations_cancellation a r hr hp hinj)
  simpa only [Nat.add_comm 1,Nat.add_sub_cancel] using hh

end P10
