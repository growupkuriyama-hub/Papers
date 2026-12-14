import P13.BooleanRoster
import P13.BooleanDeterminize
import Mathlib.Algebra.BigOperators.Pi

/-! A separate positive-word bit prevents an all-zero exponent
vector from masquerading as rejection by every positive grammar.
The epsilon membership vector is tested separately. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.Parikh
open scoped BigOperators

def unitVec {d : ℕ} (j : Fin d) (i : Fin d) : ℕ := if i=j then 1 else 0

def positiveCodes (d : ℕ) : List (LinearCode (Fin d→ℕ)) :=
  List.ofFn fun j => ⟨unitVec j,List.ofFn unitVec⟩

theorem positive_codes_exact {d : ℕ} (v : Fin d→ℕ) :
    (∃ C∈positiveCodes d,C.accepts v) ↔ ∃ j,v j≠0 := by
  have hL (j : Fin d) :
      (⟨unitVec j,List.ofFn (unitVec (d:=d))⟩ : LinearCode (Fin d→ℕ)).accepts v ↔ v j≠0 := by
    let C : LinearCode (Fin d→ℕ) := ⟨unitVec j,List.ofFn unitVec⟩
    have hlen : C.periods.length=d := List.length_ofFn
    have hCalc (x : Fin C.periods.length→ℕ) (i : Fin d) :
        coeffValue C.periods.get x i=x (Fin.cast hlen.symm i) := by
      unfold coeffValue
      rw [Finset.sum_apply]
      have hi (s : Fin C.periods.length) :
          (x s • C.periods.get s) i = if s=Fin.cast hlen.symm i then x s else 0 := by
        change x s * ((List.ofFn unitVec).get s) i=_
        simp only [List.get_eq_getElem,List.getElem_ofFn,unitVec]
        split
        · rename_i he
          have hEq : s=Fin.cast hlen.symm i := Fin.ext (congrArg Fin.val he).symm
          simp [hEq]
        · rename_i he
          have hNe : s ≠ Fin.cast hlen.symm i := fun h => he (Fin.ext (congrArg Fin.val h).symm)
          simp [hNe]
      simp only [hi,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change C.accepts v ↔ v j≠0
    rw [LinearCode.coeff_exact]
    constructor
    · rintro ⟨k,hK⟩
      have hJ := congrFun hK j
      change unitVec j j+coeffValue C.periods.get k j=v j at hJ
      rw [hCalc] at hJ
      simp only [unitVec,if_true] at hJ
      omega
    · intro hJ
      let k (i : Fin C.periods.length) := v (Fin.cast hlen i)-unitVec j (Fin.cast hlen i)
      refine ⟨k,funext fun i => ?_⟩
      change unitVec j i+coeffValue C.periods.get k i=v i
      rw [hCalc]
      have hi : Fin.cast hlen (Fin.cast hlen.symm i)=i := Fin.ext rfl
      dsimp only [k]
      rw [hi]
      by_cases he : i=j
      · subst i
        simp only [unitVec,if_true]
        omega
      · simp [unitVec,he]
  simp only [positiveCodes,List.mem_ofFn]
  constructor
  · rintro ⟨C,⟨j,rfl⟩,h⟩
    exact ⟨j,(hL j).mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨_,⟨j,rfl⟩,(hL j).mpr h⟩

theorem cat_nonempty {A : Type*} {d : ℕ} (u : Fin d→PosWord A) {l : List (Fin d)} :
    catBlocks u l=[] ↔ l=[] := by
  cases l with
  | nil => simp [catBlocks]
  | cons j l => simp [catBlocks,List.flatMap_cons,word_ne_nil u j]

theorem exponent_ne_one {A : Type*} {d : ℕ} (u : Fin d→PosWord A) (v : Fin d→ℕ) :
    exponentWord u v≠1 ↔ ∃ j,v j≠0 := by
  have hI : exponentWord u v=1 ↔ exponents v=[] := by
    constructor
    · intro h
      exact (cat_nonempty u).mp (congrArg FreeMonoid.toList h)
    · intro h
      simp [exponentWord,h,catBlocks]
  rw [ne_eq,hI]
  constructor
  · intro h
    cases he : exponents v with
    | nil => exact (h he).elim
    | cons j l =>
      refine ⟨j,?_⟩
      have hJ := exponent_count v j
      rw [he,List.count_cons_self] at hJ
      omega
  · rintro ⟨j,hJ⟩ he
    exact hJ ((exponent_count v j).symm.trans (by rw [he]; rfl))

end P13.BooleanComparison
