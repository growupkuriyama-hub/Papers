import P10.CongruenceBound
import Mathlib.Data.Finite.Card

namespace P10

-- Polynomial parameters include arbitrary algebra elements, not just
-- those that happen to be realized by a ground term.
inductive LinearPolynomial (S : Signature.{0}) (A : Type) : Type → Type 1
  | param (p : A) : LinearPolynomial S A PEmpty
  | hole : LinearPolynomial S A PUnit
  | fork (f : S.Symbol) {H : Fin (S.arity f) → Type}
      (cs : ∀ i, LinearPolynomial S A (H i)) : LinearPolynomial S A (Sigma H)

def LinearPolynomial.value {S : Signature.{0}} {A H : Type} (a : Algebra S A) :
    LinearPolynomial S A H → (H → A) → A
  | .param p, _ => p
  | .hole, v => v PUnit.unit
  | .fork f cs, v => a.op f fun i => (cs i).value a fun h => v ⟨i,h⟩

def LinearContext.polynomial {S : Signature.{0}} {A H : Type} (a : Algebra S A) :
    LinearContext S H → LinearPolynomial S A H
  | .ground t => .param (t.eval a)
  | .hole => .hole
  | .fork f cs => .fork f fun i => (cs i).polynomial a

@[simp] theorem LinearContext.polynomial_value {S : Signature.{0}} {A H : Type}
    (a : Algebra S A) (c : LinearContext S H) (v : H → A) :
    (c.polynomial a).value a v = c.value a v := by
  induction c with
  | ground => rfl
  | hole => rfl
  | fork f cs ih =>
    simp only [polynomial, LinearPolynomial.value, LinearContext.value, ih]

def ObserverCongruence.SequentialAbelian {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) : Prop :=
  ∀ (H : Type) [Fintype H] (c : LinearPolynomial S A H) (base : H → A),
    ∃ ord : H ≃ Fin (Fintype.card H), ∀ (l u : Nat) (v w z : H → A),
      l ≤ u → u ≤ Fintype.card H →
      (∀ i, e.eqv.r (base i) (v i)) →
      (∀ i, e.eqv.r (base i) (w i)) →
      (∀ i, e.eqv.r (base i) (z i)) →
      c.value a (fun i => if (ord i).val < l then v i else z i) =
        c.value a (fun i => if (ord i).val < l then v i else
          if (ord i).val < u then w i else z i) →
      c.value a z =
        c.value a (fun i => if l ≤ (ord i).val ∧ (ord i).val < u then w i else z i)

def ObserverCongruence.LinearAbelian {S : Signature.{0}} {A : Type}
    {a : Algebra S A} (e : ObserverCongruence a) : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H] (c : LinearPolynomial S A H)
    (U : Finset H) (base v v' w w' : H → A),
    (∀ i, e.eqv.r (base i) (v i)) → (∀ i, e.eqv.r (base i) (v' i)) →
    (∀ i, e.eqv.r (base i) (w i)) → (∀ i, e.eqv.r (base i) (w' i)) →
    c.value a (fun i => if i ∈ U then w i else v i) =
      c.value a (fun i => if i ∈ U then w' i else v i) →
    c.value a (fun i => if i ∈ U then w i else v' i) =
      c.value a (fun i => if i ∈ U then w' i else v' i)

theorem ObserverCongruence.LinearAbelian.sequential {S : Signature.{0}} {A : Type}
    {a : Algebra S A} {e : ObserverCongruence a} (h : e.LinearAbelian) :
    e.SequentialAbelian := by
  classical
  intro H ih c base
  let ord := Fintype.equivFin H
  refine ⟨ord,?_⟩
  intro l u v w z hlu hu hv hw hz he
  let U := Finset.univ.filter fun i : H => l ≤ (ord i).val ∧ (ord i).val < u
  let V (i : H) := if (ord i).val < l then v i else z i
  have hV (i : H) : e.eqv.r (base i) (V i) := by
    by_cases h : (ord i).val < l <;> simp [V,h,hv, hz]
  have hleft : (fun i => if i ∈ U then z i else V i) = V := by
    funext i
    by_cases h : (ord i).val < l <;> simp [U,V,h,Nat.not_le_of_lt]
  have hright : (fun i => if i ∈ U then w i else V i) =
      (fun i => if (ord i).val < l then v i else if (ord i).val < u then w i else z i) := by
    funext i
    by_cases h : (ord i).val < l <;> simp [U,V,h,Nat.not_le_of_lt, Nat.le_of_not_gt]
  have hex := h H c U base V z z w hV hz hz hw (by
    rw [hleft,hright]
    exact he)
  simpa [U] using hex

theorem ObserverCongruence.sequentialAbelian_cancellation {S : Signature.{0}} {A : Type}
    {a : Algebra S A} [Finite A] (e : ObserverCongruence a)
    (h : e.SequentialAbelian) (s : Nat)
    (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s) :
    CongruenceCancellationBound e s := by
  intro H fH dH c p p' _ heq hsH hfull
  obtain ⟨ord,hord⟩ := h H (c.polynomial a) p
  let n := Fintype.card H
  let pref (j : Nat) (i : H) := if (ord i).val < j then p' i else p i
  have hpref (j : Nat) (i : H) : e.eqv.r (p i) (pref j i) := by
    by_cases hi : (ord i).val < j
    · simpa [pref,hi] using heq i
    · simp only [pref,hi,if_false]
      exact e.eqv.refl (p i)
  let outputs (j : Fin (n+1)) : {q : A // e.eqv.r (c.value a p) q} :=
    ⟨c.value a (pref j.val),c.value_congruent e (hpref j.val)⟩
  have hdistinct (l u : Fin (n+1)) (hlt : l < u) : outputs l ≠ outputs u := by
    intro he
    have he' : c.value a (pref l.val) = c.value a (pref u.val) := congrArg Subtype.val he
    have hle : l.val ≤ u.val := Nat.le_of_lt (show l.val < u.val from hlt)
    have hu : u.val ≤ n := by have := u.isLt; omega
    have hprefix : (fun i => if (ord i).val < l.val then p' i else
        if (ord i).val < u.val then p' i else p i) = pref u.val := by
      funext i
      by_cases hi : (ord i).val < l.val
      · simp [hi,pref,lt_of_lt_of_le hi hle]
      · simp [hi,pref]
    have hc := hord l.val u.val p' p' p hle hu heq heq (fun _ => e.eqv.refl _)
    simp only [LinearContext.polynomial_value,hprefix] at hc
    have hf := hc he'
    let U := Finset.univ.filter fun i : H => l.val ≤ (ord i).val ∧ (ord i).val < u.val
    have hU : U.Nonempty := by
      let j : Fin n := ⟨l.val,lt_of_lt_of_le (show l.val < u.val from hlt) hu⟩
      refine ⟨ord.symm j,?_⟩
      simp [U,j,show l.val < u.val from hlt]
    have hsw : switchAt U p p' =
        fun i => if l.val ≤ (ord i).val ∧ (ord i).val < u.val then p' i else p i := by
      funext i
      simp [switchAt,U]
    exact hfull U hU (hsw ▸ hf.symm)
  have hinj : Function.Injective outputs := fun l u he => by
    rcases lt_trichotomy l u with hlt | h | hgt
    · exact False.elim (hdistinct l u hlt he)
    · exact h
    · exact False.elim (hdistinct u l hgt he.symm)
  have hb := (Finite.card_le_of_injective outputs hinj).trans (hs (c.value a p))
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hb
  exact (Nat.not_succ_le_self n) (hb.trans hsH)

theorem RTG.typedThickness_sequentialAbelian {S : Signature.{0}} {Q A : Type}
    [Fintype Q] [Fintype A] (g : RTG S Q) (a : Algebra S A) (e : ObserverCongruence a)
    [Fintype (Quotient e.eqv)] (r s T : Nat)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r)
    (hT : g.typedThickness e.quotAlg ≤ T)
    (h : e.SequentialAbelian) (hs : ∀ p, Nat.card {q : A // e.eqv.r p q} ≤ s) :
    g.typedThickness a ≤ T+(s-1)*(g.realizedPairs a).card*(1+(r-1)*T) :=
  g.typedThickness_of_congruence a e r s T hr hT (e.sequentialAbelian_cancellation h s hs)

end P10
