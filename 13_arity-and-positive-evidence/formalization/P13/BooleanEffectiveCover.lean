import P13.BooleanExponents
import P13.ParikhFiniteLinear
import P13.BooleanTypingProduct

/-! A genuinely list-computable positive bounded product covering
the full normalized range. Empty pieces are skipped rather than
introducing empty blocks in the exponent counter. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.Collect P13.Parikh

variable {A : Type*} [DecidableEq A]

def positiveShort (letters : List A) (c : ℕ) : List (PosWord A) :=
  (listsAtMost letters c).attach.filterMap fun z =>
    if h : z.val=[] then none
    else some ⟨FreeMonoid.ofList z.val,fun he => h (congrArg FreeMonoid.toList he)⟩

theorem positive_short_full (letters : List A) (all : ∀ a,a∈letters) (c : ℕ)
    (w : PosWord A) (hw : w.val.length≤c) : w∈positiveShort letters c := by
  have hM : w.val.toList∈listsAtMost letters c :=
    (lists_exact ..).mpr ⟨hw,fun a _ => all a⟩
  have hp : w.val.toList≠[] := fun he => w.property (FreeMonoid.toList.injective he)
  unfold positiveShort
  apply List.mem_filterMap.mpr
  refine ⟨⟨w.val.toList,hM⟩,by simp,?_⟩
  rw [dif_neg hp]
  exact congrArg some (Subtype.ext (FreeMonoid.ofList_toList _))

def blocks (letters : List A) (c k : ℕ) : List (PosWord A) :=
  (List.replicate k (positiveShort letters c)).flatten

private theorem parts_fit (letters : List A) (all : ∀ a,a∈letters) (c k : ℕ)
    (ps : List (Scan.Piece A)) (hLen : ps.length≤k) (hC : ∀ p∈ps,p.1.length≤c) :
    Fits ((blocks letters c k).map Subtype.val) (Scan.product ps) := by
  induction k generalizing ps with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)]
    exact .nil
  | succ k ih =>
    cases ps with
    | nil => exact Fits.empty _
    | cons p ps =>
      have hRest := ih ps (Nat.le_of_succ_le_succ hLen) (fun r hr => hC r (List.mem_cons_of_mem _ hr))
      have hThis : Fits ((positiveShort letters c).map Subtype.val) (p.1^p.2) := by
        by_cases he : p.1=1
        · rw [he,one_pow]
          exact Fits.empty _
        · let b : PosWord A := ⟨p.1,he⟩
          exact fits_one (List.mem_map.mpr ⟨b,positive_short_full letters all c b (hC p List.mem_cons_self),rfl⟩) _
      simpa only [blocks,List.replicate_succ,List.flatten_cons,List.map_append,Scan.product,
        List.map_cons,List.prod_cons] using hThis.append hRest

theorem bounded_fits (letters : List A) (all : ∀ a,a∈letters) {c k : ℕ} {w : Word A}
    (hw : BoundedShape c k w) :
    Fits ((blocks letters c k).map Subtype.val) w := by
  obtain ⟨ps,hL,hC,rfl⟩ := hw
  exact parts_fit letters all c k ps hL hC

omit [DecidableEq A] in
private theorem product_cons (b : PosWord A) (bs : List (PosWord A)) (v : Fin (bs.length+1)→ℕ) :
    exponentWord (b::bs).get v=b.val^(v 0)*exponentWord bs.get (fun i => v i.succ) := by
  rw [exponent_product,exponent_product]
  simp only [List.ofFn_succ,List.prod_cons,List.get_cons_zero,List.get_cons_succ]
  rfl

omit [DecidableEq A] in
theorem fits_vector (bs : List (PosWord A)) (w : Word A) :
    Fits (bs.map Subtype.val) w ↔ ∃ v : Fin bs.length→ℕ,exponentWord bs.get v=w := by
  induction bs generalizing w with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨Fin.elim0,rfl⟩
    · rintro ⟨v,rfl⟩; exact .nil
  | cons b bs ih =>
    constructor
    · intro h
      cases h with
      | cons _ e h =>
        obtain ⟨v,he⟩ := (ih _).mp h
        refine ⟨Fin.cases e v,?_⟩
        rw [product_cons,Fin.cases_zero]
        simp only [Fin.cases_succ,he]
    · rintro ⟨v,rfl⟩
      rw [product_cons]
      exact .cons _ _ ((ih _).mpr ⟨_,rfl⟩)

variable {I : Type*} {S : I→Type*}
variable [Fintype A] [Fintype I] [DecidableEq I]
variable [∀ i, Semigroup (S i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

def comparisonBlocks (s : ∀ i,PosWord A→ₙ* S i) (letters : List A) : List (PosWord A) :=
  let _ := s
  let c := blockLength A (∀ i, S i)
  blocks letters c (3*(Fintype.card A^c)+1)

theorem normalize_in_cover (s : ∀ i,PosWord A→ₙ* S i) (letters : List A) (all : ∀ a,a∈letters)
    (w : Word A) :
    ∃ v : Fin (comparisonBlocks s letters).length→ℕ,
      exponentWord (comparisonBlocks s letters).get v=familyNormalize s w := by
  apply (fits_vector ..).mp
  exact bounded_fits letters all (one_power_bounded (normalize_one_power (commonTyping s) w))

end P13.BooleanComparison
