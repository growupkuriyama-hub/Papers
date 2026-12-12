import P13.PrefixTransport
import P13.BoundedCount

/-! A computable cardinality bound for the states of one prefix-table entry.
The recurrence driver and resource accounting are not asserted here. -/
namespace P13.Search

open P11.FixedTyping

variable {A S : Type*} [Fintype A] [LinearOrder A] [Semigroup S]
  [Fintype S] [DecidableEq S]

def prefixFuel (A S : Type*) [Fintype A] [Fintype S] (n : ℕ) : ℕ :=
  let c := blockLength A S
  let b := 9*Fintype.card A^c+1
  (((Fintype.card A+1)^c)^b*(n+1)^b) * Fintype.card A

def entryStates (s : PosWord A →ₙ* S) (n : ℕ) : Set (Word A) :=
  {w | ∃ (p : Word A) (a : A), p.length = n ∧ selectedMove s p = none ∧
      w = p * FreeMonoid.of a}

theorem entryStates_card (s : PosWord A →ₙ* S) (n : ℕ) :
    (entryStates s n).Finite ∧ (entryStates s n).ncard ≤ prefixFuel A S n := by
  classical
  let c := blockLength A S
  let b := 9*Fintype.card A^c+1
  let C : Set (Word A) := {w | w.length ≤ n ∧ BoundedShape c b w}
  let V : Set (Word A × A) := C ×ˢ Set.univ
  let out (pa : Word A × A) := pa.1*FreeMonoid.of pa.2
  have hC : C.Finite := by
    have hAll : Set.range (Subtype.val : ShortWord A n → Word A) =
        {w : Word A | w.length ≤ n} := by
      ext w
      constructor
      · rintro ⟨a,rfl⟩
        exact a.property
      · intro h
        exact ⟨⟨w,h⟩,rfl⟩
    have hF : ({w : Word A | w.length ≤ n}).Finite :=
      hAll ▸ Set.finite_range (Subtype.val : ShortWord A n → Word A)
    exact hF.subset (fun _ h => h.1)
  have hV : V.Finite := hC.prod (Set.toFinite Set.univ)
  have ho : entryStates s n ⊆ out '' V := by
    rintro w ⟨p,a,hlen,hmove,rfl⟩
    exact ⟨(p,a),⟨⟨hlen.le,selectedMove_none_shape s hmove⟩,Set.mem_univ a⟩,rfl⟩
  refine ⟨(hV.image _).subset ho, ?_⟩
  calc
    _ ≤ (out '' V).ncard := Set.ncard_le_ncard ho (hV.image _)
    _ ≤ V.ncard := Set.ncard_image_le hV
    _ = C.ncard * Fintype.card A := by
      have he : hV.toFinset = hC.toFinset ×ˢ (Finset.univ : Finset A) := by
        ext pa
        simp only [Set.Finite.mem_toFinset,Finset.mem_product,Finset.mem_univ,and_true]
        exact ⟨fun h => h.1,fun h => ⟨h,Set.mem_univ pa.2⟩⟩
      rw [Set.ncard_eq_toFinset_card V hV, he, Finset.card_product,
        Finset.card_univ, ← Set.ncard_eq_toFinset_card C hC]
    _ ≤ prefixFuel A S n := Nat.mul_le_mul_right _ (bounded_shape_explicit c b n)

end P13.Search
