import P13.NativeEnlargedOperator
import P13.EnlargedData
import P13.CollectScan

/-! Exact unrestricted preimages for Proposition "Reduced characteristic
samples". No fixed-cap bounded-domain assumption is needed here. The
enumerator is finite, not asserted to be polynomial. -/
namespace P13.NativeUnrestrictedData

open P11.FixedTyping P13.Collect
variable {A S : Type} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def boundedWords (alphabet : List A) (l : ℕ) : Finset (Word A) :=
  (((List.range (l+1)).flatMap (EnlargedData.wordsAt alphabet)).map FreeMonoid.ofList).toFinset

omit [Fintype A] in
theorem boundedWords_exact (alphabet : List A) (all : ∀ a, a ∈ alphabet) (l : ℕ)
    (w : Word A) : w ∈ boundedWords alphabet l ↔ w.length ≤ l := by
  have lengths (n : ℕ) (v : List A) (h : v ∈ EnlargedData.wordsAt alphabet n) :
      v.length = n := by
    induction n generalizing v with
    | zero =>
      simp [EnlargedData.wordsAt] at h
      simp [h]
    | succ n ih =>
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      simp [ih t ht]
  rw [boundedWords,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨n,hn,hvn⟩ := List.mem_flatMap.mp hv
    change v.length ≤ l
    rw [lengths n v hvn]
    exact Nat.le_of_lt_succ (List.mem_range.mp hn)
  · intro hw
    exact ⟨w.toList,List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (Nat.lt_succ_of_le hw),
      EnlargedData.mem_wordsAt alphabet all w.toList⟩,FreeMonoid.ofList_toList w⟩

def pool (alphabet : List A) (K : Finset (Word A)) : Finset (Word A) :=
  boundedWords alphabet (K.sup FreeMonoid.length)

def data (s : PosWord A →ₙ* S) (alphabet : List A) (K : Finset (Word A)) : Finset (Word A) :=
  NativeEnlargedOperator.extra (normalize s) (pool alphabet K) K

theorem data_exact (s : PosWord A →ₙ* S) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (K : Finset (Word A)) (w : Word A) :
    w ∈ data s alphabet K ↔ w ∈ K ∨ normalize s w ∈ K := by
  rw [data,NativeEnlargedOperator.exact_extra,pool,boundedWords_exact alphabet all]
  constructor
  · rintro (h | ⟨_,h⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · refine .inr ⟨?_,h⟩
      rw [(normalize_sound s w).length_eq]
      exact Finset.le_sup (f:=FreeMonoid.length) h

theorem domain_contains_witnesses (s : PosWord A →ₙ* S) (alphabet : List A)
    (all : ∀ a, a ∈ alphabet) (F K : Finset (Word A)) (h : F.image (normalize s) ⊆ K) :
    F ⊆ pool alphabet K := by
  intro w hw
  apply (boundedWords_exact alphabet all _ w).2
  rw [(normalize_sound s w).length_eq]
  exact Finset.le_sup (f:=FreeMonoid.length) (h (Finset.mem_image.mpr ⟨w,hw,rfl⟩))

end P13.NativeUnrestrictedData
