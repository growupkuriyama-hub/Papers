import P13.CollectBoundedLanguage

/-! Enumerating a fixed bounded expression uses a fixed-length
vector of exponents, not a search through all words up to the input
length. A separate recognizer can select a bounded regular sublanguage. -/
namespace P13.Collect.BoundedWordEnumeration
open P11.FixedTyping

variable {A : Type*} [DecidableEq A]
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def expand (bs : List (Word A)) (f : Fin bs.length→ℕ) : Word A :=
  (List.ofFn fun i => bs[i.val] ^ f i).prod

omit [DecidableEq A] in
theorem expand_cons (b : Word A) (bs : List (Word A)) (f : Fin (b::bs).length→ℕ) :
    expand (b::bs) f=b^(f (show Fin (b::bs).length from (0 : Fin (bs.length+1))))*expand bs (fun i => f i.succ) := by
  simp only [expand,List.ofFn_succ,List.prod_cons]
  rfl

omit [DecidableEq A] in
theorem expand_fits (bs : List (Word A)) (f : Fin bs.length→ℕ) : Fits bs (expand bs f) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [expand_cons]
    exact .cons b _ (ih _)

omit [DecidableEq A] in
theorem fits_expand_of_length {bs : List (Word A)} {w : Word A} (h : Fits bs w)
    {l : ℕ} (hle : w.length≤l) :
    ∃ f : Fin bs.length→Fin (l+1), expand bs (fun i => (f i).val)=w := by
  induction h with
  | nil => exact ⟨fun i => Fin.elim0 i,rfl⟩
  | @cons b e bs w h ih =>
    have hl' : w.length≤l := by
      rw [FreeMonoid.length_mul] at hle
      omega
    obtain ⟨f,hf⟩ := ih hl'
    by_cases hb : b=1
    · refine ⟨Fin.cases (0 : Fin (l+1)) f,?_⟩
      rw [expand_cons]
      simp only [Fin.cases_zero,Fin.val_zero,pow_zero,one_mul,Fin.cases_succ,hf,hb,one_pow]
    · have hp : 1≤b.length :=
        Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr hb)
      have he : e≤l := by
        have hh := Nat.mul_le_mul_right e hp
        rw [Nat.one_mul] at hh
        rw [FreeMonoid.length_mul,P11.FixedTyping.LowerCodeWords.len_pow] at hle
        omega
      refine ⟨Fin.cases (⟨e,by omega⟩ : Fin (l+1)) f,?_⟩
      rw [expand_cons]
      simp only [Fin.cases_zero,Fin.cases_succ,hf]

def raw (bs : List (Word A)) (l : ℕ) : Finset (Word A) :=
  (Finset.univ : Finset (Fin bs.length→Fin (l+1))).image (fun f => expand bs (fun i => (f i).val))

def words (bs : List (Word A)) (l : ℕ) (recognize : Word A→Bool) : Finset (Word A) :=
  (raw bs l).filter (fun w => w.length≤l ∧ recognize w=true)

theorem words_exact (bs : List (Word A)) (l : ℕ) (recognize : Word A→Bool) (w : Word A) :
    w∈words bs l recognize ↔ Fits bs w ∧ w.length≤l ∧ recognize w=true := by
  rw [words,Finset.mem_filter]
  constructor
  · rintro ⟨hr,hl,hh⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨expand_fits bs _,hl,hh⟩
  · rintro ⟨h,hl,hh⟩
    obtain ⟨f,he⟩ := fits_expand_of_length h hl
    exact ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,he⟩,hl,hh⟩

theorem raw_card (bs : List (Word A)) (l : ℕ) : (raw bs l).card≤(l+1)^bs.length := by
  calc
    _ ≤ (Finset.univ : Finset (Fin bs.length→Fin (l+1))).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_fun]

theorem words_card (bs : List (Word A)) (l : ℕ) (recognize : Word A→Bool) :
    (words bs l recognize).card≤(l+1)^bs.length :=
  (Finset.card_filter_le ..).trans (raw_card bs l)

end P13.Collect.BoundedWordEnumeration
