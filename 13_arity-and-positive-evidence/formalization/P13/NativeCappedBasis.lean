import P13.BoundedWordEnumeration
import P13.CappedProductDomain

/-! Instantiate the fixed product domain with a bounded regular basis
plus the singleton letters. The regular basis enumeration is the same
bounded-expression enumeration used by the native learner. -/
namespace P13.NativeCappedBasis

open P13.Collect
variable {A : Type} [DecidableEq A]

def boundedBasis (bs : List (Word A)) (R : RegularExpression A) (l : ℕ) :
    Finset (Word A) :=
  BoundedWordEnumeration.words bs l (fun w => R.rmatch w.toList)

theorem mem_boundedBasis (bs : List (Word A)) (R : RegularExpression A) (l : ℕ)
    (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w) (w : Word A) :
    w ∈ boundedBasis bs R l ↔ w.length ≤ l ∧ w.toList ∈ R.matches' := by
  rw [boundedBasis, BoundedWordEnumeration.words_exact]
  constructor
  · rintro ⟨_,hn,hm⟩
    exact ⟨hn,(RegularExpression.rmatch_iff_matches' _ _).mp hm⟩
  · rintro ⟨hn,hm⟩
    exact ⟨hR w hm,hn,(RegularExpression.rmatch_iff_matches' _ _).mpr hm⟩

def spellings (l : ℕ) : List (Word A) → List (Word A)
  | [] => [1]
  | b :: bs => (List.range (l+1)).flatMap fun n => (spellings l bs).map fun w => b^n*w

omit [DecidableEq A] in
theorem spellings_exact (bs : List (Word A)) (l : ℕ) (w : Word A) :
    w ∈ spellings l bs ↔ ∃ f : Fin bs.length → Fin (l+1),
      BoundedWordEnumeration.expand bs (fun i => (f i).val) = w := by
  induction bs generalizing w with
  | nil =>
    constructor
    · intro h
      obtain rfl : w = 1 := by simpa [spellings] using h
      exact ⟨Fin.elim0,rfl⟩
    · rintro ⟨_,rfl⟩
      simp [spellings,BoundedWordEnumeration.expand]
  | cons b bs ih =>
    constructor
    · intro h
      obtain ⟨n,hn,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨f,hf⟩ := (ih u).mp hu
      refine ⟨Fin.cases (⟨n,List.mem_range.mp hn⟩ : Fin (l+1)) f,?_⟩
      simp [BoundedWordEnumeration.expand_cons,hf]
    · rintro ⟨f,rfl⟩
      rw [BoundedWordEnumeration.expand_cons]
      exact List.mem_flatMap.mpr ⟨(f (show Fin (b::bs).length from (0 : Fin (bs.length+1)))).val,List.mem_range.mpr (f (show Fin (b::bs).length from (0 : Fin (bs.length+1)))).isLt,
        List.mem_map.mpr ⟨_, (ih _).2 ⟨fun j => f j.succ,rfl⟩,rfl⟩⟩

omit [DecidableEq A] in
theorem spellings_length (bs : List (Word A)) (l : ℕ) :
    (spellings l bs).length = (l+1)^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [spellings,List.length_flatMap]
    simp [ih,Nat.pow_succ,Nat.mul_comm]

def regularSpellings (bs : List (Word A)) (R : RegularExpression A) (l : ℕ) : List (List A) :=
  EnlargedData.image id (((spellings l bs).filter fun w =>
    decide (w.length ≤ l) && R.rmatch w.toList).map FreeMonoid.toList)

theorem regularSpellings_exact (bs : List (Word A)) (R : RegularExpression A) (l : ℕ)
    (w : List A) : w ∈ regularSpellings bs R l ↔ FreeMonoid.ofList w ∈ boundedBasis bs R l := by
  simp only [regularSpellings,EnlargedData.mem_image,id_eq,exists_eq_right,
    List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,spellings_exact]
  rw [boundedBasis,BoundedWordEnumeration.words_exact]
  constructor
  · rintro ⟨v,⟨⟨f,rfl⟩,hn,hm⟩,rfl⟩
    simp only [FreeMonoid.ofList_toList]
    exact ⟨BoundedWordEnumeration.expand_fits bs _,hn,hm⟩
  · rintro ⟨h,hn,hm⟩
    exact ⟨FreeMonoid.ofList w,⟨BoundedWordEnumeration.fits_expand_of_length h hn,hn,hm⟩,rfl⟩

theorem regularSpellings_length (bs : List (Word A)) (R : RegularExpression A) (l : ℕ) :
    (regularSpellings bs R l).length = (boundedBasis bs R l).card := by
  classical
  have hn := EnlargedData.nodup_image id (((spellings l bs).filter fun w =>
    decide (w.length ≤ l) && R.rmatch w.toList).map FreeMonoid.toList)
  let L := (regularSpellings bs R l).toFinset
  have he : L.image FreeMonoid.ofList = boundedBasis bs R l := by
    ext w
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact (regularSpellings_exact bs R l v).1 (List.mem_toFinset.mp hv)
    · intro h
      exact Finset.mem_image.mpr ⟨w.toList,
        List.mem_toFinset.mpr ((regularSpellings_exact bs R l w.toList).2 (by simpa using h)),
        FreeMonoid.ofList_toList w⟩
  rw [←he, Finset.card_image_of_injective _ FreeMonoid.ofList.injective]
  exact (List.toFinset_card_of_nodup hn).symm

def factors (bs : List (Word A)) (R : RegularExpression A)
    (letters : List A) (l : ℕ) : List (List A) :=
  regularSpellings bs R l ++
    if l = 0 then [] else letters.map (fun a => [a])

def fullFactor (R : RegularExpression A) (w : List A) : Prop :=
  w ∈ R.matches' ∨ ∃ a, w = [a]

theorem factors_exact (bs : List (Word A)) (R : RegularExpression A)
    (letters : List A) (all : ∀ a, a ∈ letters) (l : ℕ)
    (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w) (w : List A) :
    w ∈ factors bs R letters l ↔ fullFactor R w ∧ w.length ≤ l := by
  have h₁ : w ∈ regularSpellings bs R l ↔
      w ∈ R.matches' ∧ w.length ≤ l := by
    rw [regularSpellings_exact,mem_boundedBasis bs R l hR]
    exact and_comm
  have h₂ : w ∈ (if l = 0 then [] else letters.map (fun a => [a])) ↔
      (∃ a, w = [a]) ∧ w.length ≤ l := by
    by_cases h : l = 0
    · subst l
      constructor
      · simp
      · rintro ⟨⟨a,rfl⟩,h⟩
        simp at h
    · rw [if_neg h,List.mem_map]
      refine ⟨?_,?_⟩
      · rintro ⟨a,_,rfl⟩
        exact ⟨⟨a,rfl⟩,by simp; omega⟩
      · rintro ⟨⟨a,rfl⟩,_⟩
        exact ⟨a,all a,rfl⟩
  rw [factors,List.mem_append,h₁,h₂,fullFactor,or_and_right]

theorem factors_length (bs : List (Word A)) (R : RegularExpression A)
    (letters : List A) (l : ℕ) :
    (factors bs R letters l).length ≤ (boundedBasis bs R l).card + letters.length := by
  by_cases h : l = 0 <;> simp [factors,h,regularSpellings_length]

theorem enumerate_fixed_cap (bs : List (Word A)) (R : RegularExpression A)
    (letters : List A) (all : ∀ a, a ∈ letters) (f c l : ℕ)
    (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w) :
    let data := P13.CappedProductDomain.listAt (factors bs R letters l) (2*f*c+2*f+1) l
    (∀ w, w ∈ data ↔ P13.CappedProductDomain.AtMost (fullFactor R) (2*f*c+2*f+1) w ∧
      w.length ≤ l) ∧ data.length ≤ ((boundedBasis bs R l).card+letters.length+1)^(2*f*c+2*f+1) := by
  dsimp only
  refine ⟨fun w => P13.CappedProductDomain.listAt_complete _ _ _ _ (factors_exact bs R letters all l hR) w,?_⟩
  exact (P13.CappedProductDomain.listAt_bound _ _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (factors_length bs R letters l) 1) _)

end P13.NativeCappedBasis
