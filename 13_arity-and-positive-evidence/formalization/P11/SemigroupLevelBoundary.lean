import P11.TransientFibreCondition
import P11.GuardedBlocks
import Mathlib.Data.Fintype.Sum

/-! The algebraic part of Result C: (F) holds for every finite onto
typing exactly at local groups. This module does not assume the
learning-theoretic classification or prove a complexity bound. -/

namespace P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private def evalPositiveList (f : A → S) (fallback : S) : List A → S
  | [] => fallback
  | a :: xs => xs.foldl (fun x b => x * f b) (f a)

private theorem foldl_mul_acc (f : A → S) (xs : List A) (p q : S) :
    xs.foldl (fun x b => x * f b) (p * q) =
      p * xs.foldl (fun x b => x * f b) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simpa only [List.foldl_cons, mul_assoc] using ih (q * f a)

private theorem positive_toList_ne_nil (x : PosWord A) : x.val.toList ≠ [] :=
  fun h => x.property (FreeMonoid.toList.injective h)

/-- A letter assignment extends to a homomorphism on nonempty words.
The fallback is never used on this domain. -/
def typingOfLetters (f : A → S) (fallback : S) : PosWord A →ₙ* S where
  toFun w := evalPositiveList f fallback w.val.toList
  map_mul' u v := by
    change evalPositiveList f fallback ((u.val * v.val).toList) =
      evalPositiveList f fallback u.val.toList * evalPositiveList f fallback v.val.toList
    rw [FreeMonoid.toList_mul]
    cases hu : u.val.toList with
    | nil => exact (positive_toList_ne_nil u hu).elim
    | cons a xs =>
      cases hv : v.val.toList with
      | nil => exact (positive_toList_ne_nil v hv).elim
      | cons b ys =>
        simp only [List.cons_append, evalPositiveList, List.foldl_append, List.foldl_cons]
        exact foldl_mul_acc f ys _ _

@[simp] theorem typingOfLetters_letter (f : A → S) (fallback : S) (a : A) :
    typingOfLetters f fallback (letter a) = f a := rfl

theorem letter_noncommuting {a b : A} (h : a ≠ b) :
    (letter a).val * (letter b).val ≠ (letter b).val * (letter a).val := by
  intro hcomm
  have hh := congrArg FreeMonoid.toList hcomm
  exact h (List.cons.inj (show [a,b] = [b,a] from hh)).1

/-- The alphabet allocation is explicit: one letter per type and a
distinct extra letter of the chosen transient idempotent type. -/
theorem exists_onto_typing_not_fibreCondition [Fintype A] [Fintype S]
    (K : MinimalIdeal S) {e : S} (he : e * e = e) (ht : e ∉ K.carrier)
    (hsize : Fintype.card S + 1 ≤ Fintype.card A) :
    ∃ s : PosWord A →ₙ* S, Function.Surjective s ∧ ¬ FibreCondition K s := by
  classical
  have hcard : Fintype.card (S ⊕ Unit) ≤ Fintype.card A := by simpa using hsize
  let ι : S ⊕ Unit ↪ A := (Fintype.equivFin (S ⊕ Unit)).toEmbedding.trans
    ((Fin.castLEEmb hcard).trans (Fintype.equivFin A).symm.toEmbedding)
  let f (a : A) : S :=
    if h : ∃ x : S, ι (Sum.inl x) = a then Classical.choose h else e
  have hleft (x : S) : f (ι (.inl x)) = x := by
    have h : ∃ y : S, ι (Sum.inl y) = ι (Sum.inl x) := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    exact Sum.inl.inj (ι.injective (Classical.choose_spec h))
  have hr : f (ι (.inr ())) = e := by
    have h : ¬ ∃ y : S, ι (Sum.inl y) = ι (Sum.inr ()) := by
      rintro ⟨x, hx⟩
      cases ι.injective hx
    simp only [f, dif_neg h]
  let s := typingOfLetters f e
  refine ⟨s, fun x => ⟨letter (ι (.inl x)), hleft x⟩, ?_⟩
  intro hF
  have hc := hF e he ht (letter (ι (.inl e))) (letter (ι (.inr ()))) (hleft e) hr
  exact letter_noncommuting (fun h => Sum.noConfusion (ι.injective h)) hc

universe u

/-- Universal validity of (F) for finite-alphabet onto typings. The
counterexample needs at most one letter more than the semigroup size. -/
theorem localGroup_iff_every_finite_typing
    {S : Type u} [Fintype S] [Semigroup S] (K : MinimalIdeal S) :
    LocalGroup S ↔ ∀ (A : Type u) [Fintype A] (s : PosWord A →ₙ* S),
      Function.Surjective s → FibreCondition K s := by
  classical
  refine ⟨fun h A _ s _ => h.fibreCondition K s, ?_⟩
  intro h e he
  apply (K.allUnits_corner_iff he).mpr
  by_contra ht
  obtain ⟨s, hs, hn⟩ := exists_onto_typing_not_fibreCondition (A := S ⊕ Unit) K he ht
    (by simp)
  exact hn (h (S ⊕ Unit) s hs)

end P11.FixedTyping
