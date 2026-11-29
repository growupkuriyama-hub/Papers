import KuriyamaMathlib.Core.Observation

/-! Finite factor enumeration and quadratic bounds for positive data.
Each factor is counted at most once, regardless of its occurrences. -/
namespace KuriyamaMathlib
open scoped BigOperators
universe u
variable {α : Type u} [DecidableEq α]

def nonemptyPrefixes : Word α → Finset (Word α)
  | [] => ∅
  | a::w => insert [a] ((nonemptyPrefixes w).image (List.cons a))

def nonemptyFactors : Word α → Finset (Word α)
  | [] => ∅
  | a::w => nonemptyPrefixes (a::w) ∪ nonemptyFactors w

def sampleFactors (D : Finset (Word α)) : Finset (Word α) :=
  D.biUnion nonemptyFactors

def sampleSize (D : Finset (Word α)) : Nat :=
  ∑ w ∈ D, (w.length+1)

theorem mem_nonemptyPrefixes (w x : Word α) :
    x ∈ nonemptyPrefixes w ↔ x ≠ [] ∧ ∃ q, w=x++q := by
  induction w generalizing x with
  | nil =>
    simp only [nonemptyPrefixes,Finset.notMem_empty, false_iff]
    rintro ⟨hne,q,he⟩
    exact hne (List.append_eq_nil_iff.mp he.symm).1
  | cons a w ih =>
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨by simp,w,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨_,q,hq⟩ := (ih y).mp hy
        exact ⟨by simp,q,congrArg (List.cons a) hq⟩
    · rintro ⟨hne,q,hq⟩
      cases x with
      | nil => contradiction
      | cons b x =>
        obtain ⟨hab,he⟩ := List.cons.inj hq
        subst b
        cases x with
        | nil => exact Finset.mem_insert_self _ _
        | cons c x =>
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨c::x,(ih _).mpr ⟨by simp,q,he⟩,rfl⟩)

theorem mem_nonemptyFactors (w x : Word α) :
    x ∈ nonemptyFactors w ↔ x ≠ [] ∧ ∃ p q, w=p++x++q := by
  induction w generalizing x with
  | nil =>
    simp only [nonemptyFactors,Finset.notMem_empty,false_iff]
    rintro ⟨hne,p,q,he⟩
    have h := (List.append_eq_nil_iff.mp he.symm).1
    exact hne (List.append_eq_nil_iff.mp h).2
  | cons a w ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨hne,q,hq⟩ := (mem_nonemptyPrefixes _ _).mp h
        exact ⟨hne,[],q,hq⟩
      · obtain ⟨hne,p,q,hq⟩ := (ih x).mp h
        exact ⟨hne,a::p,q,congrArg (List.cons a) hq⟩
    · rintro ⟨hne,p,q,hq⟩
      cases p with
      | nil =>
        exact Finset.mem_union_left _ ((mem_nonemptyPrefixes _ _).mpr ⟨hne,q,hq⟩)
      | cons b p =>
        have h := (List.cons.inj hq).2
        exact Finset.mem_union_right _ ((ih x).mpr ⟨hne,p,q,h⟩)

theorem sampleFactors_spec (D : Finset (Word α)) (x : Word α) :
    x ∈ sampleFactors D ↔ x ≠ [] ∧ ∃ w ∈ D, ∃ p q, w=p++x++q := by
  constructor
  · intro h
    obtain ⟨w,hw,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hn,p,q,he⟩ := (mem_nonemptyFactors w x).mp hx
    exact ⟨hn,w,hw,p,q,he⟩
  · rintro ⟨hn,w,hw,p,q,he⟩
    exact Finset.mem_biUnion.mpr ⟨w,hw,(mem_nonemptyFactors w x).mpr ⟨hn,p,q,he⟩⟩

theorem sample_word_charge (D : Finset (Word α)) (w : Word α) (hw : w ∈ D) :
    w.length+1 ≤ sampleSize D := by
  unfold sampleSize
  exact Finset.single_le_sum (f := fun w => w.length+1) (fun _ _ => Nat.zero_le _) hw

theorem sampleFactor_length (D : Finset (Word α)) (x : Word α)
    (hx : x ∈ sampleFactors D) : x.length ≤ sampleSize D := by
  obtain ⟨_,w,hw,p,q,he⟩ := (sampleFactors_spec D x).mp hx
  have h := congrArg List.length he
  simp only [List.length_append] at h
  have hb := sample_word_charge D w hw
  omega

theorem nonemptyPrefixes_card (w : Word α) :
    (nonemptyPrefixes w).card ≤ w.length := by
  induction w with
  | nil => simp [nonemptyPrefixes]
  | cons a w ih =>
    rw [nonemptyPrefixes,List.length_cons]
    have h := Finset.card_insert_le (s := (nonemptyPrefixes w).image (List.cons a)) [a]
    have hi : ((nonemptyPrefixes w).image (List.cons a)).card ≤ (nonemptyPrefixes w).card :=
      Finset.card_image_le
    omega

theorem nonemptyFactors_card (w : Word α) :
    2*(nonemptyFactors w).card ≤ w.length*(w.length+1) := by
  induction w with
  | nil => simp [nonemptyFactors]
  | cons a w ih =>
    rw [nonemptyFactors,List.length_cons]
    have h := Finset.card_union_le (nonemptyPrefixes (a::w)) (nonemptyFactors w)
    have hp := nonemptyPrefixes_card (a::w)
    simp only [List.length_cons] at hp
    nlinarith

theorem sampleFactors_card (D : Finset (Word α)) :
    2*(sampleFactors D).card ≤ (sampleSize D)^2 := by
  induction D using Finset.induction_on with
  | empty => simp [sampleFactors,sampleSize]
  | @insert w D hw ih =>
    rw [sampleFactors,Finset.biUnion_insert,sampleSize,Finset.sum_insert hw]
    change 2*(nonemptyFactors w ∪ sampleFactors D).card ≤ (w.length+1+sampleSize D)^2
    have h := Finset.card_union_le (nonemptyFactors w) (sampleFactors D)
    have hf := nonemptyFactors_card w
    have hp : 0 ≤ (w.length+1)*sampleSize D := Nat.zero_le _
    nlinarith

def allSampleFactors (D : Finset (Word α)) : Finset (Word α) :=
  insert [] (sampleFactors D)

theorem allSampleFactors_card (D : Finset (Word α)) (hD : 2 ≤ sampleSize D) :
    (allSampleFactors D).card ≤ (sampleSize D)^2 := by
  have h := sampleFactors_card D
  have hi := Finset.card_insert_le (s := sampleFactors D) ([] : Word α)
  unfold allSampleFactors
  nlinarith

end KuriyamaMathlib
