import P11.MinimalCorner
import P11.GroupPrefixSplice

/-! Raw semigroup payload of the occupied-scale step in the many-sentinel
lemma. There is no typed grammar, scale count, or length claim here. -/

namespace P11.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The raw type between identical sentinel endpoints, including
the two endpoints themselves. Gaps may be empty. -/
def anchoredProduct (k : S) : List (WithOne S) → WithOne S
  | [] => k
  | x :: xs => (k : WithOne S) * x * anchoredProduct k xs

theorem anchoredProduct_eq_corner_prod {k : S} (hk : k*k=k) (xs : List (WithOne S)) :
    letI := Corner.monoid k hk
    anchoredProduct k xs = (((xs.map (Corner.cap hk)).prod).val : WithOne S) := by
  letI := Corner.monoid k hk
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [anchoredProduct, List.map_cons, List.prod_cons, Corner.val_mul hk,
      WithOne.coe_mul, Corner.coe_cap, ih]
    let c := (xs.map (Corner.cap hk)).prod
    have h : (k : WithOne S) * (c.val : WithOne S) = (c.val : WithOne S) := by
      rw [← WithOne.coe_mul, c.property.1]
    change (k : WithOne S) * x * (c.val : WithOne S) =
      (k : WithOne S) * x * (k : WithOne S) * (c.val : WithOne S)
    rw [mul_assoc ((k : WithOne S) * x), h]

theorem anchoredProduct_of_pure {k : S} (hk : k*k=k) (xs : List (WithOne S))
    (hp : ∀ x ∈ xs, Corner.cap hk x =
      (letI := Corner.monoid k hk; (1 : Corner k))) :
    anchoredProduct k xs = (k : WithOne S) := by
  letI := Corner.monoid k hk
  have h : (xs.map (Corner.cap hk)).prod = 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, hp x (by simp), one_mul]
      exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
  rw [anchoredProduct_eq_corner_prod hk, h]
  rfl

theorem corner_cap_of_absorption {k e : S} (hk : k*k=k) (he : k*e=k) :
    Corner.cap hk (e : WithOne S) = (letI := Corner.monoid k hk; (1 : Corner k)) := by
  apply Subtype.ext
  change k*e*k = k
  rw [he, hk]

private theorem list_prod_map_one {A G : Type*} [Monoid G] (xs : List A) :
    (xs.map (fun _ => (1 : G))).prod = 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]

/-- A finite group product has a nonempty neutral interval as soon
as there are at least as many factors as group elements. -/
theorem exists_neutral_group_interval {G : Type*} [Group G] [Fintype G] (gs : List G)
    (hlen : Fintype.card G ≤ gs.length) :
    ∃ i j, i < j ∧ j ≤ gs.length ∧ ((gs.take j).drop i).prod = 1 := by
  let xs := gs.map (fun g => ((1 : G),g))
  obtain ⟨i,j,hij,hj,hp⟩ := exists_prefixSplice_preserving_product xs
    (by simpa only [xs, List.length_map] using hlen)
  refine ⟨i,j,hij,by simpa only [xs, List.length_map] using hj,?_⟩
  simpa only [prefixSplice, List.prod_append, xs, ← List.map_take, ← List.map_drop,
    List.map_map, Function.comp_def, list_prod_map_one, List.map_id', one_mul, mul_one] using hp

namespace MinimalIdeal

variable [Finite S]

/-- Map a gap to a unit in the local monoid. Its underlying value is
literally the sandwiched raw type. -/
noncomputable def gapUnit (K : MinimalIdeal S) {k : S} (hk : k*k=k)
    (hkK : k ∈ K.carrier) (x : WithOne S) :
    letI := Corner.monoid k hk; (Corner k)ˣ :=
  letI := Corner.monoid k hk
  (K.isUnit_corner hk hkK (Corner.cap hk x)).unit

theorem gapUnit_val (K : MinimalIdeal S) {k : S} (hk : k*k=k)
    (hkK : k ∈ K.carrier) (x : WithOne S) :
    letI := Corner.monoid k hk
    (K.gapUnit hk hkK x : Corner k) = Corner.cap hk x := by
  letI := Corner.monoid k hk
  exact (K.isUnit_corner hk hkK (Corner.cap hk x)).unit_spec

/-- For h gaps with h at least the order of the local group at k,
one nonempty consecutive interval of shortened gaps has raw type k
between its endpoints. No commutativity or uniform filling assumption
on individual gaps is used. -/
theorem exists_neutral_anchored_interval (K : MinimalIdeal S) {k : S}
    (hk : k*k=k) (hkK : k ∈ K.carrier) (xs : List (WithOne S))
    (hlen : letI := Corner.monoid k hk; Nat.card (Corner k)ˣ ≤ xs.length) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ anchoredProduct k ((xs.take j).drop i) = (k : WithOne S) := by
  letI := Corner.monoid k hk
  letI : Finite (Corner k)ˣ := Finite.of_injective _ Units.ext
  letI := Fintype.ofFinite (Corner k)ˣ
  let gs := xs.map (K.gapUnit hk hkK)
  obtain ⟨i,j,hij,hj,h⟩ := exists_neutral_group_interval gs
    (by simpa only [gs, List.length_map, ← Nat.card_eq_fintype_card] using hlen)
  refine ⟨i,j,hij,by simpa only [gs, List.length_map] using hj,?_⟩
  rw [anchoredProduct_eq_corner_prod hk]
  have hc : (((xs.take j).drop i).map (Corner.cap hk)).prod = 1 := by
    have hv := congrArg (fun u : (Corner k)ˣ => (u : Corner k)) h
    change ↑((gs.take j).drop i).prod = (1 : Corner k) at hv
    rw [show (gs.take j).drop i = ((xs.take j).drop i).map (K.gapUnit hk hkK) by
      simp only [gs, ← List.map_take, ← List.map_drop]] at hv
    have haux (ys : List (WithOne S)) :
        (↑(ys.map (K.gapUnit hk hkK)).prod : Corner k) =
          (ys.map (Corner.cap hk)).prod := by
      induction ys with
      | nil => rfl
      | cons z zs ih =>
        simp only [List.map_cons, List.prod_cons, Units.val_mul, K.gapUnit_val hk hkK, ih]
    exact (haux _).symm.trans hv
  rw [hc]
  rfl

end MinimalIdeal

end P11.FixedTyping
