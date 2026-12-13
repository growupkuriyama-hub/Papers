import P11.LocalPeriodSamePhase
import P11.LocalPeriodCellInstall
import P13.OneHolePowers
import Mathlib.Data.Nat.ModEq

/-! Removing an entire number of periods preserves the literal
power even if the removed interval is not aligned to copy starts. -/
namespace P13.OneHole
open P11.FixedTyping.LocalPeriod

variable {A : Type*}

theorem drop_whole_periods (a : List A) {R i d : ℕ}
    (hFit : i+d*a.length≤R*a.length) :
    (powerWord a R).take i ++ (powerWord a R).drop (i+d*a.length)=powerWord a (R-d) := by
  have hi : i≤(R-d)*a.length := by
    rw [Nat.sub_mul]
    omega
  have hTotal : ((powerWord a R).take i ++ (powerWord a R).drop (i+d*a.length)).length =
      (R-d)*a.length := by
    rw [List.length_append,List.length_take,List.length_drop,powerWord_length,
      Nat.min_eq_left (by omega),Nat.sub_mul]
    omega
  apply List.ext_getElem?
  intro j
  by_cases hj : j<(R-d)*a.length
  · have hjR : j<R*a.length := hj.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    by_cases hji : j < i
    · have hL : j<((powerWord a R).take i).length := by
        rw [List.length_take,powerWord_length,Nat.min_eq_left (by omega)]
        exact hji
      rw [List.getElem?_append_left hL,List.getElem?_take_of_lt hji,powerWord_letter a R hjR,
        powerWord_letter a (R-d) hj]
    · have hL : ((powerWord a R).take i).length≤j := by
        rw [List.length_take,powerWord_length,Nat.min_eq_left (by omega)]
        omega
      have hOff : i+d*a.length+(j-((powerWord a R).take i).length)=j+d*a.length := by
        rw [List.length_take,powerWord_length,Nat.min_eq_left (by omega)]
        omega
      have hJ' : j+d*a.length<R*a.length := by
        rw [Nat.sub_mul] at hj
        omega
      rw [List.getElem?_append_right hL,List.getElem?_drop,hOff,
        powerWord_letter a R hJ',powerWord_letter a (R-d) hj]
      rw [Nat.add_mul_mod_self_right]
  · have h₁ : j≥((powerWord a R).take i ++ (powerWord a R).drop (i+d*a.length)).length := by omega
    have h₂ : j≥(powerWord a (R-d)).length := by rw [powerWord_length]; omega
    rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]


/-- A shorter same-phase slice can be grafted into a power. If
the two cut widths differ by d full periods, the result is the
power with d copies removed. -/
theorem replace_same_phase_slice (a : List A) {R i j m d : ℕ}
    (hi : i+m+d*a.length≤R*a.length) (hj : j+m≤R*a.length)
    (hPhase : i%a.length=j%a.length) :
    (powerWord a R).take i ++ slice (powerWord a R) j m ++
      (powerWord a R).drop (i+m+d*a.length)=powerWord a (R-d) := by
  rw [←slice_same_phase a (by omega) hj hPhase]
  change (powerWord a R).take i++((powerWord a R).drop i).take m++
    (powerWord a R).drop ((i+m)+d*a.length)=_
  rw [←List.take_add]
  exact drop_whole_periods a hi


open P11.FixedTyping

variable {S : Type*} [Semigroup S]

/-- Same start and end phase, together with a legal graft, rule out
a strictly smaller width. The accepting contexts need only belong
to the target language, not pass any of the independent tests. -/
theorem width_le_of_period_graft {L : Set (Word A)} (s : PosWord A →ₙ* S) (a : PosWord A)
    (hSub : SubOne L s) (idem : s a*s a=s a)
    {R i j n m : ℕ} (hR : (R : WithTop ℕ)≤period L a) (hm : 0<m)
    (hi : i+n≤R*a.val.length) (hj : j+m≤R*a.val.length)
    (hstart : i%a.val.length=j%a.val.length)
    (hend : (i+n)%a.val.length=(j+m)%a.val.length)
    (l r : Word A) (hOld : l*a.val^R*r∈L)
    (graft : l*FreeMonoid.ofList ((powerWord a.val.toList R).take i ++
        slice (powerWord a.val.toList R) j m ++ (powerWord a.val.toList R).drop (i+n))*r∈L) :
    n≤m := by
  by_contra h
  have hlt : m<n := by omega
  have hWidths : m ≡ n [MOD a.val.length] :=
    (Nat.ModEq.add_left_cancel (n:=a.val.length) hstart hend).symm
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hWidths
  have hD : n=m+d*a.val.length := by rw [Nat.mul_comm] at hd; omega
  have hp : 0<d := by
    by_contra hzero
    have he : d=0 := by omega
    rw [he,Nat.zero_mul,Nat.add_zero] at hD
    omega
  have hRD : d<R := Nat.lt_of_mul_lt_mul_right (by omega : d*a.val.length<R*a.val.length)
  rw [hD,←Nat.add_assoc i] at hi graft
  have hNew := replace_same_phase_slice a.val.toList hi hj hstart
  change (powerWord a.val.toList R).take i ++ slice (powerWord a.val.toList R) j m ++
    (powerWord a.val.toList R).drop (i+m+d*a.val.length)=powerWord a.val.toList (R-d) at hNew
  rw [hNew,powerWord_ofList,FreeMonoid.ofList_toList] at graft
  exact distinct_powers_of_le_period s a hSub idem hR (by omega : 0<R-d)
    (by omega : R-d<R) (le_refl _) l r ⟨graft,hOld⟩

end P13.OneHole
