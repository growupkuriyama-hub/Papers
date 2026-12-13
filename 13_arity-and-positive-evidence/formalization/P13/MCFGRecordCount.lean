import P13.MCFGRecordCore

/-! Counting the finite record once it is known to distinguish
different savings. There is one bounded normalized word per
component, not one independently counted word per requested slot. -/
namespace P13.MCFG.Record

open P13.Collect

abbrev ResidueCode (A : Type*) (c k n : ℕ) :=
  {w : Word A // w.length≤n ∧ OnePowerShape c k w}

instance {A : Type*} [Finite A] (c k n : ℕ) : Finite (ResidueCode A c k n) :=
  Finite.of_injective (fun z : ResidueCode A c k n => (⟨z.val,z.property.1⟩ : ShortWord A n))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ShortWord A n => z.val) h))

theorem residue_code_count {A : Type*} [Finite A] (c k n : ℕ) :
    Nat.card (ResidueCode A c k n) ≤ Nat.card (Skeleton A c k)*(n+1)^k := by
  exact (Set.Nat.card_coe_set_eq {w : Word A | w.length≤n ∧ OnePowerShape c k w}).trans_le
    (one_power_card c k n)

/-- If record equality forces saving equality, the number of
levels is bounded by the d-fold product of one-coordinate counts.
The conclusion still uses the checked numeric savings inequality,
rather than inferring a grammar bound from regularity alone. -/
theorem count_from_records {A : Type*} [Finite A] {c k p d : ℕ}
    (levels : Finset ℕ) (code : (↑levels : Type) → Fin d → ResidueCode A c k p)
    (determines : ∀ x y, code x=code y → x.val=y.val) {n T : ℕ}
    (h : n≤levels.card*T) :
    n≤(Nat.card (Skeleton A c k)*(p+1)^k)^d*T := by
  classical
  letI : Fintype (ResidueCode A c k p) := Fintype.ofFinite _
  have hi : Function.Injective code := fun x y hxy => Subtype.ext (determines x y hxy)
  have hc := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card] at hc
  exact h.trans (Nat.mul_le_mul_right T (hc.trans (Nat.pow_le_pow_left (residue_code_count c k p) d)))

end P13.MCFG.Record
