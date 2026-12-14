import P13.AppendixAlignedBlocks
import P13.AppendixBinaryAligned
import P13.Observation

/-! Appendix A.7: fixed typings on a finite chain and the unique
passing word in each radix-weighted aligned language. -/
namespace P13.AppendixRadix
open P11.FixedTyping P13.WeightedAlignment P13.Observation

def chainSemigroup (D : ℕ) : Semigroup (Fin (D+1)) where
  mul := max
  mul_assoc := max_assoc

local instance (priority := high) (D : ℕ) : Mul (Fin (D+1)) := (chainSemigroup D).toMul
local instance (D : ℕ) : Semigroup (Fin (D+1)) := chainSemigroup D
local instance : Semigroup Bool := P13.AppendixBinary.orSemigroup

def maxIndex {D : ℕ} (w : List (Fin (D+1))) : Fin (D+1) :=
  w.foldr max 0

theorem maximum_concat {D : ℕ} (u w : List (Fin (D+1))) :
    maxIndex (u++w)=max (maxIndex u) (maxIndex w) := by
  induction u with
  | nil => exact (max_eq_right (Fin.zero_le _)).symm
  | cons a u ih =>
    change max a (maxIndex (u++w))=max (max a (maxIndex u)) (maxIndex w)
    rw [ih,max_assoc]

def typing (D : ℕ) : PosWord (Fin (D+1))→ₙ*Fin (D+1) where
  toFun w := maxIndex w.val.toList
  map_mul' x y := maximum_concat x.val.toList y.val.toList

def flagged (D : ℕ) : PosWord (Fin (D+1))→ₙ*Bool where
  toFun w := w.val.toList.any fun i => decide (i≠0)
  map_mul' _ _ := List.any_append

def weights {D : ℕ} (K : ℕ) (i : Fin (D+1)) : ℕ := K^i.val

theorem weights_positive {D K : ℕ} (hK : 0<K) (a : Fin (D+1)) : 0<weights K a :=
  Nat.pow_pos hK

theorem weights_chain (D K : ℕ) (a b : Fin (D+1)) : weights K a∣weights K b ∨ weights K b∣weights K a := by
  rcases le_total a.val b.val with h|h
  · exact .inl (pow_dvd_pow K h)
  · exact .inr (pow_dvd_pow K h)

theorem weights_max {D K : ℕ} (hk : 0<K) {w : List (Fin (D+1))} (h : w≠[]) :
    largest (weights K) w=weights K (maxIndex w) := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    have hMon : Monotone (weights (D:=D) K) :=
      fun _ _ h => Nat.pow_le_pow_right hk h
    by_cases hE : w=[]
    · subst w
      change max (weights K a) 0=weights K (max a 0)
      rw [max_eq_left (Nat.zero_le _),max_eq_left (Fin.zero_le _)]
    · change max (weights K a) (largest (weights K) w)=weights K (max a (maxIndex w))
      rw [ih hE,hMon.map_max]

def language (D K : ℕ) : Set (Word (Fin (D+1))) :=
  weightedLanguage (weights K) (K^(D+1))

theorem promised (D K : ℕ) (hK : 0<K) : SubOne (language D K) (typing D) := by
  apply weighted_substitution (weights K) (typing D) (weights_positive hK) (weights_chain D K)
  intro x y h
  have hx : x.val.toList≠[] := fun h => x.property (FreeMonoid.toList.injective h)
  have hy : y.val.toList≠[] := fun h => y.property (FreeMonoid.toList.injective h)
  rw [weights_max hK hx,weights_max hK hy]
  exact congrArg (weights K) h

theorem typing_onto (D : ℕ) : Function.Surjective (typing D) := by
  intro e
  refine ⟨letter e,?_⟩
  change max e 0=e
  exact max_eq_left (Fin.zero_le _)

theorem flagged_onto {D : ℕ} (hD : 0<D) : Function.Surjective (flagged D) := by
  intro e
  cases e with
  | false => exact ⟨letter 0,rfl⟩
  | true =>
    let a : Fin (D+1) := ⟨1,Nat.succ_lt_succ hD⟩
    refine ⟨letter a,?_⟩
    have h : a≠0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    change (decide (a≠0) || false)=true
    simp [h]

theorem unmarked_replicate {D : ℕ} (w : PosWord (Fin (D+1))) (hw : flagged D w=false) :
    w.val.toList=List.replicate w.val.toList.length 0 := by
  have hA (a : Fin (D+1)) (ha : a∈w.val.toList) : a=0 := by
    by_contra hNe
    have hv : flagged D w=true := List.any_eq_true.mpr ⟨a,ha,decide_eq_true hNe⟩
    exact Bool.false_ne_true (hw.symm.trans hv)
  exact List.eq_replicate_of_mem hA

theorem restricted_condition (D : ℕ) :
    RestrictedFibreCondition ({{false}} : Tests Bool) (flagged D) := by
  intro e he
  cases e with
  | true =>
    obtain ⟨_,k,hK,_,_,_,_,_,_⟩ := he
    have hh : (true || k)=k := hK.2.2.1
    exact (hK.2.1 hh.symm).elim
  | false =>
    intro x y hx hy
    apply FreeMonoid.toList.injective
    rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul]
    have hx' := unmarked_replicate x hx
    have hy' := unmarked_replicate y hy
    calc
      _ = List.replicate x.val.toList.length 0 ++ List.replicate y.val.toList.length 0 :=
        congrArg₂ List.append hx' hy'
      _ = List.replicate y.val.toList.length 0++List.replicate x.val.toList.length 0 := by
        rw [←List.replicate_add,←List.replicate_add]
        exact congrArg (fun n => List.replicate n (0 : Fin (D+1))) (Nat.add_comm _ _)
      _ = _ := (congrArg₂ List.append hy' hx').symm

def pure (D K : ℕ) : Word (Fin (D+1)) :=
  FreeMonoid.ofList (List.replicate (K^(D+1)) 0)

theorem weight_zeros (D K n : ℕ) :
    total (weights (D:=D) K) (List.replicate n 0)=n := by
  simp [total,List.map_replicate,weights]

theorem zeros_aligned (D K n b : ℕ) :
    Aligned (weights (D:=D) K) b (List.replicate n 0) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    change K^0∣b ∧ Aligned (weights K) (b+K^0) (List.replicate n 0)
    rw [pow_zero]
    exact ⟨one_dvd _,ih _⟩

theorem pure_mem (D K : ℕ) : pure D K∈language D K :=
  ⟨weight_zeros D K _,zeros_aligned D K _ 0⟩

theorem unique_passing {D K : ℕ} {w : PosWord (Fin (D+1))}
    (hW : w.val∈language D K) (hT : flagged D w=false) : w.val=pure D K := by
  have hE := unmarked_replicate w hT
  have hh := congrArg (total (weights (D:=D) K)) hE
  rw [hW.1,weight_zeros] at hh
  apply FreeMonoid.toList.injective
  simpa only [pure,FreeMonoid.toList_ofList,hh] using hE

theorem pure_length (D K : ℕ) : (pure D K).length=K^(D+1) := List.length_replicate

end P13.AppendixRadix
