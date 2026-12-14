import P13.AppendixSlidingWindows
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Appendix B.1: the exact short word, or the two boundary strings
and the ordered factor product for long words, is a congruence. -/
namespace P13.AppendixSliding

variable {A H : Type*} [Monoid H]

theorem prefix_append_prefix (k : ℕ) (u v : List A) :
    (u++v).take k = (u.take k++v.take k).take k := by
  by_cases h : k ≤ u.length
  · rw [List.take_append_of_le_length h,List.take_append_of_le_length (by
      rw [List.length_take_of_le h]),List.take_take,min_self]
  · have hu : u.length ≤ k := by omega
    rw [List.take_of_length_le hu]
    simp only [List.take_append_eq_append_take,List.take_take,
      Nat.min_eq_left (Nat.sub_le _ _)]

theorem suffix_reverse (k : ℕ) (w : List A) : (suffix k w).reverse = w.reverse.take k :=
  List.take_reverse.symm

theorem suffix_append_suffix (k : ℕ) (u v : List A) :
    suffix k (u++v) = suffix k (suffix k u++suffix k v) := by
  apply List.reverse_injective
  simp only [suffix_reverse,List.reverse_append]
  exact prefix_append_prefix k v.reverse u.reverse

abbrev WindowCode (A : Type*) := List A ⊕ (List A × List A)

def isLong (k : ℕ) (w : List A) : Bool := decide (2*k ≤ w.length)

def windowCode (k : ℕ) (w : List A) : WindowCode A :=
  if isLong k w then .inr (w.take k,suffix k w) else .inl w

def prefixCode (k : ℕ) : WindowCode A → List A
  | .inl w => w.take k
  | .inr (p,_) => p

def suffixCode (k : ℕ) : WindowCode A → List A
  | .inl w => suffix k w
  | .inr (_,q) => q

def isLongCode : WindowCode A → Bool
  | .inl _ => false
  | .inr _ => true

@[simp] theorem prefixCode_word (k : ℕ) (w : List A) :
    prefixCode k (windowCode k w) = w.take k := by
  unfold windowCode
  split <;> rfl

@[simp] theorem suffixCode_word (k : ℕ) (w : List A) :
    suffixCode k (windowCode k w) = suffix k w := by
  unfold windowCode
  split <;> rfl

@[simp] theorem isLongCode_word (k : ℕ) (w : List A) :
    isLongCode (windowCode k w) = isLong k w := by
  unfold windowCode
  split
  · next h => exact h.symm
  · next h => cases he : isLong k w <;> simp_all [isLongCode]

theorem long_congr {k : ℕ} {u u' : List A} (h : windowCode k u = windowCode k u') :
    (2*k ≤ u.length ↔ 2*k ≤ u'.length) := by
  have hc := congrArg isLongCode h
  simpa [isLong] using hc

theorem short_congr {k : ℕ} {u u' : List A} (h : windowCode k u = windowCode k u')
    (hs : u.length < 2*k) : u=u' := by
  have hs' : ¬ 2*k ≤ u'.length := fun hh => (Nat.not_le_of_gt hs) ((long_congr h).mpr hh)
  simpa [windowCode,isLong,Nat.not_le_of_gt hs,hs'] using h

theorem long_append_congr {k : ℕ} {u v u' v' : List A}
    (hu : windowCode k u = windowCode k u') (hv : windowCode k v = windowCode k v') :
    (2*k ≤ (u++v).length ↔ 2*k ≤ (u'++v').length) := by
  by_cases hl : 2*k ≤ u.length
  · have hr := (long_congr hu).mp hl
    simp only [List.length_append]
    exact iff_of_true (by omega) (by omega)
  · by_cases hl' : 2*k ≤ v.length
    · have hr := (long_congr hv).mp hl'
      simp only [List.length_append]
      exact iff_of_true (by omega) (by omega)
    · rw [short_congr hu (by omega),short_congr hv (by omega)]

theorem windowCode_append_congr {k : ℕ} {u v u' v' : List A}
    (hu : windowCode k u = windowCode k u') (hv : windowCode k v = windowCode k v') :
    windowCode k (u++v) = windowCode k (u'++v') := by
  have hp : u.take k = u'.take k := by simpa using congrArg (prefixCode k) hu
  have hq : v.take k = v'.take k := by simpa using congrArg (prefixCode k) hv
  have hs : suffix k u = suffix k u' := by simpa using congrArg (suffixCode k) hu
  have ht : suffix k v = suffix k v' := by simpa using congrArg (suffixCode k) hv
  by_cases hl : 2*k ≤ (u++v).length
  · have hr := (long_append_congr hu hv).mp hl
    simp only [windowCode,isLong,hl,hr,decide_true,if_true,Sum.inr.injEq,Prod.mk.injEq]
    exact ⟨(prefix_append_prefix k u v).trans (by rw [hp,hq,←prefix_append_prefix]),
      (suffix_append_suffix k u v).trans (by rw [hs,ht,←suffix_append_suffix])⟩
  · have hh : u.length < 2*k ∧ v.length < 2*k := by
      rw [List.length_append] at hl
      omega
    rw [short_congr hu hh.1,short_congr hv hh.2]

def rawProduct (k : ℕ) (ν : List A → H) (w : List A) : H :=
  ((windows k w).map ν).prod

def gamma (k : ℕ) (ν : List A → H) (w : List A) : H :=
  if isLong k w then rawProduct k ν w else 1

def signature (k : ℕ) (ν : List A → H) (w : List A) : WindowCode A × H :=
  (windowCode k w,gamma k ν w)

def delta (k : ℕ) (ν : List A → H) (x y : List A) : H :=
  rawProduct k ν (x++y)

theorem rawProduct_append (k : ℕ) (ν : List A → H) (u v : List A) :
    rawProduct k ν (u++v) =
      rawProduct k ν u * delta k ν (suffix k u) (v.take k) * rawProduct k ν v := by
  simp only [rawProduct,delta,windows_append k u v,boundary,List.map_append,List.prod_append]

theorem gamma_long_append {k : ℕ} {ν : List A → H} {u v : List A}
    (hu : 2*k ≤ u.length) (hv : 2*k ≤ v.length) :
    gamma k ν (u++v) = gamma k ν u * delta k ν (suffix k u) (v.take k) * gamma k ν v := by
  have ha : 2*k ≤ (u++v).length := by simp only [List.length_append]; omega
  simpa only [gamma,isLong,hu,hv,ha,decide_true,if_true] using rawProduct_append k ν u v

theorem rawProduct_congr {k : ℕ} {ν : List A → H} {u u' : List A}
    (h : signature k ν u = signature k ν u') : rawProduct k ν u = rawProduct k ν u' := by
  have hC := congrArg Prod.fst h
  have hG := congrArg Prod.snd h
  by_cases hl : 2*k ≤ u.length
  · have hr := (long_congr hC).mp hl
    simpa [signature,gamma,isLong,hl,hr] using hG
  · rw [short_congr hC (by omega)]

theorem signature_append_congr {k : ℕ} {ν : List A → H} {u v u' v' : List A}
    (hu : signature k ν u = signature k ν u') (hv : signature k ν v = signature k ν v') :
    signature k ν (u++v) = signature k ν (u'++v') := by
  have huC := congrArg Prod.fst hu
  have hvC := congrArg Prod.fst hv
  refine Prod.ext (windowCode_append_congr huC hvC) ?_
  have hq : v.take k = v'.take k := by simpa [signature] using congrArg (prefixCode k) hvC
  have hs : suffix k u = suffix k u' := by simpa [signature] using congrArg (suffixCode k) huC
  change gamma k ν (u++v) = gamma k ν (u'++v')
  by_cases hl : 2*k ≤ (u++v).length
  · have hr := (long_append_congr huC hvC).mp hl
    simp only [gamma,isLong,hl,hr,decide_true,if_true]
    rw [rawProduct_append,rawProduct_append,rawProduct_congr hu,rawProduct_congr hv,hq,hs]
  · have hr : ¬ 2*k ≤ (u'++v').length := fun hh => hl ((long_append_congr huC hvC).mpr hh)
    simp only [gamma,isLong,hl,hr,decide_false,Bool.false_eq_true,if_false]

end P13.AppendixSliding
