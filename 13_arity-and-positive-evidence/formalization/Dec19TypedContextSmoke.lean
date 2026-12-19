import P13.TupleContext

namespace P13.TupleContext

open P11.FixedTyping

/-- Paper 13, Lemma 2.1 as restated in #852: first the pair of
fillings of a specified type. -/
theorem dec19_pair_at_type {A S : Type*} [Semigroup S] {d : Nat}
    {s : PosWord A →ₙ* S} {L : Set (Word A)} (h : SubAt s L d)
    (m : Fin d → S) {x y : Tuple A d} {E : TupleContext A d}
    (tx : type s x = m) (ty : type s y = m)
    (hx : E.accepts L x) (hy : E.accepts L y) : typedEquiv s L x y :=
  h (tx.trans ty.symm) ⟨E, hx, hy⟩

/-- The length corollary requires inequivalence only within the
specified type, not across types. -/
theorem dec19_length_at_type {A S : Type*} [Semigroup S] {d : Nat}
    {s : PosWord A →ₙ* S} {L : Set (Word A)} (h : SubAt s L d)
    (m : Fin d → S)
    (neq : ∀ {x y}, type s x = m → type s y = m →
      totalLength x ≠ totalLength y → ¬typedEquiv s L x y)
    {E : TupleContext A d} {x y : Tuple A d}
    (tx : type s x = m) (ty : type s y = m)
    (hx : E.accepts L x) (hy : E.accepts L y) : totalLength x = totalLength y := by
  by_contra hn
  exact neq tx ty hn (dec19_pair_at_type h m tx ty hx hy)

/-- The equivalence used after #854 moves the rectangle form into §3. -/
theorem dec19_rectangle_iff {A S : Type*} [Semigroup S] {d : Nat}
    (s : PosWord A →ₙ* S) (L : Set (Word A)) :
    SubAt s L d ↔ ∀ ⦃x y : Tuple A d⦄, type s x = type s y →
      ∀ ⦃E F : TupleContext A d⦄, E.accepts L x → E.accepts L y →
        F.accepts L x → F.accepts L y := by
  constructor
  · intro h _ _ ht _ _ hx hy hFx
    exact rectangle h ht hx hy hFx
  · rintro h x y ht ⟨E, hx, hy⟩
    refine ⟨ht, Set.ext (fun F => ?_)⟩
    exact ⟨h ht hx hy, h ht.symm hy hx⟩

#print axioms dec19_rectangle_iff
#print axioms P13.subTwo_refine
#print axioms dec19_pair_at_type
#print axioms one_context_one_class
#print axioms dec19_length_at_type

end P13.TupleContext
