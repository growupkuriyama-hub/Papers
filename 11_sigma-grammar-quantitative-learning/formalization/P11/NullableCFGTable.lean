import P11.NullableCFGThickness
import P11.Saturation

/-! A finite-table implementation of nullable elimination. The
semantic positive grammar does not have to assume an oracle for
nullability: a cardinality-fuel chart computes the least closed set. -/

namespace P11.FixedTyping.NullableBinaryCFG

open P11.Saturation

variable {N A : Type*}

/-- Explicit productions in the four binary-form rule shapes. -/
structure RuleTable (N A : Type*) where
  initial : Finset N
  empty : Finset N
  letter : Finset (N × A)
  unit : Finset (N × N)
  pair : Finset (N × N × N)

namespace RuleTable

def raw (R : RuleTable N A) : NullableBinaryCFG N A where
  initial := R.initial
  empty X := X ∈ R.empty
  terminal X a := (X, a) ∈ R.letter
  single X Y := (X, Y) ∈ R.unit
  pair X Y Z := (X, Y, Z) ∈ R.pair

variable [DecidableEq N]

def clauses (R : RuleTable N A) : Finset (Clause N) :=
  ((R.empty.image fun X => (X, ∅)) ∪
    (R.unit.image fun p => (p.1, {p.2}))) ∪
    (R.pair.image fun p => (p.1, {p.2.1, p.2.2}))

theorem chart_derivation_sound {R : RuleTable N A} {X : N}
    (h : Derivable R.clauses X) : R.raw.Nullable X := by
  induction h with
  | rule r hr hp ih =>
    rcases Finset.mem_union.mp hr with hr | hr
    · rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨.empty hY, rfl⟩
      · obtain ⟨⟨Y, Z⟩, hYZ, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨q, hq⟩ := ih Z (by simp)
        exact ⟨.unit hYZ q, hq⟩
    · obtain ⟨⟨Y, Z, W⟩, hYZW, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨q, hq⟩ := ih Z (by simp)
      obtain ⟨r, hr⟩ := ih W (by simp)
      exact ⟨.fork hYZW q r, by simp [Parse.yield, hq, hr]⟩

theorem chart_derivation_complete {R : RuleTable N A} {X : N}
    (p : R.raw.Parse X) (h : p.yield = []) : Derivable R.clauses X := by
  induction p with
  | @empty X hX =>
    exact .rule (X, ∅)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X, hX, rfl⟩)))
      (fun y hy => (Finset.not_mem_empty y hy).elim)
  | leaf _ => simp [Parse.yield] at h
  | @unit X Y hXY q ih =>
    apply Derivable.rule (X, {Y})
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(X, Y), hXY, rfl⟩)))
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ih h
  | @fork X Y Z hXYZ p q ihp ihq =>
    have he := List.append_eq_nil_iff.mp h
    apply Derivable.rule (X, {Y, Z})
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(X, Y, Z), hXYZ, rfl⟩))
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ihp he.1
    · obtain rfl := Finset.mem_singleton.mp hz
      exact ihq he.2

variable [Fintype N]

def nullableTable (R : RuleTable N A) : Finset N := chart R.clauses Finset.univ

theorem nullableTable_spec (R : RuleTable N A) (X : N) :
    X ∈ R.nullableTable ↔ R.raw.Nullable X := by
  rw [nullableTable, chart_spec R.clauses Finset.univ (fun _ _ => Finset.mem_univ _) X]
  exact ⟨chart_derivation_sound, fun ⟨p, h⟩ => chart_derivation_complete p h⟩

def skipRight (R : RuleTable N A) : Finset (N × N) :=
  (R.pair.filter fun p => p.2.2 ∈ R.nullableTable).image fun p => (p.1, p.2.1)

def skipLeft (R : RuleTable N A) : Finset (N × N) :=
  (R.pair.filter fun p => p.2.1 ∈ R.nullableTable).image fun p => (p.1, p.2.2)

def positiveUnits (R : RuleTable N A) : Finset (N × N) :=
  (R.unit ∪ R.skipRight) ∪ R.skipLeft

theorem skipRight_spec (R : RuleTable N A) (X Y : N) :
    (X, Y) ∈ R.skipRight ↔ ∃ Z, (X, Y, Z) ∈ R.pair ∧ R.raw.Nullable Z := by
  simp only [skipRight, Finset.mem_image, Finset.mem_filter, nullableTable_spec]
  constructor
  · rintro ⟨⟨U, V, W⟩, ⟨h, hn⟩, he⟩
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact ⟨W, h, hn⟩
  · rintro ⟨Z, hr, hn⟩
    exact ⟨(X, Y, Z), ⟨hr, hn⟩, rfl⟩

theorem skipLeft_spec (R : RuleTable N A) (X Y : N) :
    (X, Y) ∈ R.skipLeft ↔ ∃ Z, (X, Z, Y) ∈ R.pair ∧ R.raw.Nullable Z := by
  simp only [skipLeft, Finset.mem_image, Finset.mem_filter, nullableTable_spec]
  constructor
  · rintro ⟨⟨U, V, W⟩, ⟨h, hn⟩, he⟩
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    exact ⟨V, h, hn⟩
  · rintro ⟨Z, hr, hn⟩
    exact ⟨(X, Z, Y), ⟨hr, hn⟩, rfl⟩

def positiveCFG (R : RuleTable N A) : BinaryCFG N A where
  initial := R.initial
  terminal X a := (X, a) ∈ R.letter
  single X Y := (X, Y) ∈ R.positiveUnits
  pair X Y Z := (X, Y, Z) ∈ R.pair

/-- Exact agreement of the executable rule conversion and the
semantic grammar; in particular all prior positive-language and
thickness theorems apply to the computed rule table. -/
theorem positiveCFG_eq (R : RuleTable N A) : R.positiveCFG = R.raw.positive := by
  suffices h :
      (fun X Y => (X, Y) ∈ R.positiveUnits) = (R.raw.positive).single by
    change BinaryCFG.mk _ _ _ _ = BinaryCFG.mk _ _ _ _
    congr 1
  funext X Y
  apply propext
  simp only [positiveUnits, Finset.mem_union, skipRight_spec, skipLeft_spec, positive, raw]
  exact or_assoc

/-- The manuscript's rule-plus-right-hand-side symbol count for
the four rule forms (initial labels are not productions). -/
def presentationSize (R : RuleTable N A) : ℕ :=
  R.empty.card + 2*R.letter.card + 2*R.unit.card + 3*R.pair.card

def positiveSize (R : RuleTable N A) : ℕ :=
  2*R.letter.card + 2*R.positiveUnits.card + 3*R.pair.card

theorem positiveUnits_card (R : RuleTable N A) :
    R.positiveUnits.card ≤ R.unit.card + 2*R.pair.card := by
  have hRight : R.skipRight.card ≤ R.pair.card :=
    (Finset.card_image_le).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hLeft : R.skipLeft.card ≤ R.pair.card :=
    (Finset.card_image_le).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hi := Finset.card_union_le R.unit R.skipRight
  have ho := Finset.card_union_le (R.unit ∪ R.skipRight) R.skipLeft
  unfold positiveUnits
  omega

theorem positiveSize_bound (R : RuleTable N A) :
    R.positiveSize ≤ R.presentationSize + 4*R.pair.card := by
  have h := R.positiveUnits_card
  unfold positiveSize presentationSize
  omega

end RuleTable
end P11.FixedTyping.NullableBinaryCFG
