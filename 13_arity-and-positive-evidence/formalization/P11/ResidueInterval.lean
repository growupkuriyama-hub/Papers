import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A positive consecutive interval with change zero modulo D.
The statement counts changes, not input words or semantic types. -/

namespace P11.FixedTyping.BinaryCFG

def indexedSum (pick : ℕ → Bool) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, i => (if pick i then x else 0) + indexedSum pick xs (i+1)

theorem indexedSum_append (pick : ℕ → Bool) (xs ys : List ℕ) (i : ℕ) :
    indexedSum pick (xs++ys) i =
      indexedSum pick xs i + indexedSum pick ys (i+xs.length) := by
  induction xs generalizing i with
  | nil => simp [indexedSum]
  | cons x xs ih =>
    simp only [List.cons_append,indexedSum,ih,List.length_cons,Nat.add_assoc]
    rw [Nat.add_comm 1 xs.length]

theorem indexedSum_none (pick : ℕ → Bool) (xs : List ℕ) (i : ℕ)
    (h : ∀ k, i≤k → k<i+xs.length → pick k=false) :
    indexedSum pick xs i=0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [indexedSum,h i (by omega) (by omega),if_neg Bool.false_ne_true,Nat.zero_add]
    exact ih _ (fun k hl hu => h k (by omega) (by omega))

theorem indexedSum_all (pick : ℕ → Bool) (xs : List ℕ) (i : ℕ)
    (h : ∀ k, i≤k → k<i+xs.length → pick k=true) :
    indexedSum pick xs i=xs.sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [indexedSum,h i (by omega) (by omega),if_pos rfl,List.sum_cons,
      ih _ (fun k hl hu => h k (by omega) (by omega))]

def between (i j k : ℕ) : Bool := decide (i≤k ∧ k<j)

theorem interval_cost (xs : List ℕ) {i j : ℕ} (hij : i≤j) (hj : j≤xs.length) :
    indexedSum (between i j) xs 0 = ((xs.take j).drop i).sum := by
  have hl : (xs.take j).length=j := by simp [Nat.min_eq_left hj]
  have h₁ : ((xs.take j).take i).length=i := by simp [hl,Nat.min_eq_left hij]
  have h₂ : ((xs.take j).drop i).length=j-i := by rw [List.length_drop,hl]
  have hsplit := (List.take_append_drop i (xs.take j)).symm
  conv_lhs => rw [← List.take_append_drop j xs, indexedSum_append,hl]
  conv_lhs => rw [hsplit,indexedSum_append,h₁]
  have hleft : indexedSum (between i j) ((xs.take j).take i) 0=0 := by
    apply indexedSum_none
    intro k hk hh
    rw [h₁] at hh
    simp [between]
    omega
  have hright : indexedSum (between i j) (xs.drop j) j=0 := by
    apply indexedSum_none
    intro k hk hh
    simp [between]
    omega
  have hmid : indexedSum (between i j) ((xs.take j).drop i) i=((xs.take j).drop i).sum := by
    apply indexedSum_all
    intro k hk hh
    rw [h₂] at hh
    simp [between]
    omega
  simp [hleft,hright,hmid]

/-- D strict savings have a nonempty consecutive group whose summed
saving is a positive multiple of D. The group is taken among an
arbitrary given list of independently replaceable occurrences. -/
theorem exists_balanced_saving (xs : List ℕ) {D : ℕ} (hD : 0<D)
    (hn : D≤xs.length) (hp : ∀ x ∈ xs, 0<x) :
    ∃ i j, i<j ∧ j≤xs.length ∧ 0<indexedSum (between i j) xs 0 ∧
      D ∣ indexedSum (between i j) xs 0 := by
  let a (i : Fin (D+1)) : Fin D :=
    ⟨(xs.take i.val).sum % D,Nat.mod_lt _ hD⟩
  have hinj : ¬Function.Injective a := by
    intro h
    have hh := Fintype.card_le_of_injective _ h
    simp at hh
    omega
  obtain ⟨u,v,huv,hnuv⟩ := Function.not_injective_iff.mp hinj
  have hne : u.val≠v.val := fun h => hnuv (Fin.ext h)
  have haux (i j : Fin (D+1)) (hij : i.val<j.val) (h : a i=a j) :
      ∃ i j, i<j ∧ j≤xs.length ∧ 0<indexedSum (between i j) xs 0 ∧
        D ∣ indexedSum (between i j) xs 0 := by
    have hj : j.val≤xs.length := by have := j.isLt; omega
    have hlen : (xs.take j.val).length=j.val := by simp [Nat.min_eq_left hj]
    let mid := (xs.take j.val).drop i.val
    have hsum : (xs.take i.val).sum + mid.sum = (xs.take j.val).sum := by
      have ht := congrArg List.sum (List.take_append_drop i.val (xs.take j.val))
      simpa only [List.sum_append,List.take_take,Nat.min_eq_left hij.le] using ht
    have hmod : (xs.take i.val).sum ≡ (xs.take j.val).sum [MOD D] := congrArg Fin.val h
    have hlt' : (xs.take i.val).sum ≤ (xs.take j.val).sum := by omega
    have hd := (Nat.modEq_iff_dvd' hlt').mp hmod
    have hmid : D ∣ mid.sum := by
      rwa [show (xs.take j.val).sum-(xs.take i.val).sum=mid.sum by omega] at hd
    have hm : mid ≠ [] := by
      intro he
      have hl : mid.length = j.val-i.val := by rw [show mid=(xs.take j.val).drop i.val from rfl,List.length_drop,hlen]
      rw [he,List.length_nil] at hl
      omega
    have hsumpos : 0<mid.sum := by
      have hpos' (x) (hx : x ∈ mid) := hp _ (List.mem_of_mem_take (List.mem_of_mem_drop hx))
      cases hl : mid with
      | nil => exact (hm hl).elim
      | cons x ys =>
        have hx := hpos' x (by simp [hl])
        simp [hl]
        omega
    refine ⟨i.val,j.val,hij,hj,?_,?_⟩
    · rw [interval_cost _ hij.le hj]
      exact hsumpos
    · rw [interval_cost _ hij.le hj]
      exact hmid
  rcases Nat.lt_or_gt_of_ne hne with hl | hh
  · exact haux u v hl huv
  · exact haux v u hh huv.symm

end P11.FixedTyping.BinaryCFG
