import P13.AppendixBinaryThickness
import P13.Observation
import P13.LowerExponentialDominates
import Mathlib.Tactic.Ring

/-! Proposition A.6: a polynomial-side typing nevertheless needs
a quadratic thickness contribution. -/
namespace P13.AppendixBinary
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open P13.Observation
open scoped BigOperators

local instance : Semigroup Bool := orSemigroup

theorem fibre_condition : RestrictedFibreCondition Set.univ observer := by
  intro e he
  cases e with
  | true =>
    obtain ⟨_,k,hK,_,_,_,_,_,_⟩ := he
    have h : (true || k)=k := hK.2.2.1
    have hT : k=true := h.symm
    exact (hK.2.1 hT).elim
  | false =>
    intro x y hx hy
    have pure_word (w : PosWord Bool) (hW : observer w=false) :
        w.val.toList=List.replicate w.val.toList.length false := by
      apply all_false_list
      intro H
      have ht : w.val.toList.any id=true := List.any_eq_true.mpr ⟨true,H,rfl⟩
      exact Bool.false_ne_true (hW.symm.trans ht)
    apply FreeMonoid.toList.injective
    rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul]
    have hx' := pure_word x hx
    have hy' := pure_word y hy
    calc
      _ = List.replicate x.val.toList.length false++List.replicate y.val.toList.length false :=
        congrArg₂ List.append hx' hy'
      _ = List.replicate y.val.toList.length false++List.replicate x.val.toList.length false := by
        rw [←List.replicate_add,←List.replicate_add,Nat.add_comm]
      _ = _ := (congrArg₂ List.append hy' hx').symm

theorem observer_onto : Function.Surjective observer := by
  intro e
  exact ⟨letter e,by cases e <;> rfl⟩

theorem must_see_abstract {K M : ℕ} (hK : 0<K) (hM : 0<M) {H : Type*}
    {op : Set (Word Bool)→H} {lang : H→Set (Word Bool)} {F F' : Set (Word Bool)}
    (hF : CharSample op lang (language K M) F)
    (hF' : CharSample op lang (P13.DeleteOutputType.deleted (extendTyping observer) (language K M) (false : WithOne Bool)) F') :
    pure K M∈F := by
  obtain ⟨w,hw,hW⟩ := P13.DeleteOutputType.both_characteristic_must_see observer (language K M) false
    ⟨purePositive hK hM,pure_target hK M,pure_type hK hM⟩ hF hF'
  rwa [unique_pure hK M (hF.2.1 hw) hW] at hw

def cost (F : Finset (Word Bool)) : ℕ := ∑ w∈F,(w.length+1)

theorem large_word_cost {F : Finset (Word Bool)} {K M : ℕ} (h : pure K M∈F) : K*M<cost F := by
  have hS := Finset.single_le_sum (f:=fun w => w.length+1) (fun _ _ => Nat.zero_le _) h
  change (pure K M).length+1≤cost F at hS
  rw [pure_length] at hS
  exact hS

theorem native_quadratic {m n : ℕ} {F : Finset (Word Bool)}
    (h : Characteristic (extendTyping observer) (grammar m n).lang F) :
    2^(m+n)<cost F := by
  rw [grammar_exact] at h
  rw [pow_add]
  exact large_word_cost (indispensable_native (Nat.pow_pos (by decide : 0<2))
    (Nat.pow_pos (by decide : 0<2)) h)

theorem square_of_thickness {n : ℕ} {F : Finset (Word Bool)}
    (h : Characteristic (extendTyping observer) (grammar n n).lang F) :
    (bound n n)^2<4*cost F := by
  have hB := native_quadratic h
  have hl : bound n n≤2*2^n := by unfold bound; omega
  calc
    _ ≤ (2*2^n)^2 := Nat.pow_le_pow_left hl 2
    _ = 4*2^(n+n) := by rw [pow_add,pow_two]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hB (by decide)

theorem no_size_polynomial_times_thickness (C d : ℕ) :
    ∃ n>0,∀ F : Finset (Word Bool),
      Characteristic (extendTyping observer) (grammar n n).lang F →
      C*(size n n)^d*bound n n<cost F := by
  obtain ⟨n,hn,he⟩ := P13.Lower.exists_exponential_beats_monomial (2*C*21^d) d
  refine ⟨n,hn,fun F h => ?_⟩
  have hS : size n n≤21*n := by rw [grammar_size]; omega
  have hT : bound n n≤2*2^n := by unfold bound; omega
  calc
    _ ≤ C*(21*n)^d*(2*2^n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _)) hT
    _ = ((2*C*21^d)*n^d)*2^n := by rw [mul_pow]; ring
    _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos (by decide : 0<2))
    _ < _ := by rw [←pow_add]; exact native_quadratic h

theorem plain_thickness_le_marked (m n : ℕ) :
    (grammar m n).HasShort (bound m n) := by
  intro X _ _
  rcases X with (i|j)
  · have hi := Nat.le_of_lt_succ i.isLt
    refine ⟨_,parse_short m n i.val hi,?_⟩
    rw [List.length_replicate]
    apply (Nat.pow_le_pow_right (by decide : 0<2) hi).trans
    have hk : 0<2^m := Nat.pow_pos (by decide)
    unfold bound
    omega
  · have hj := Nat.le_of_lt_succ j.isLt
    refine ⟨_,parseC m n j.val hj,?_⟩
    rw [List.length_replicate]
    apply (Nat.pow_le_pow_right (by decide : 0<2) hj).trans
    have hn : 0<2^n := Nat.pow_pos (by decide)
    unfold bound
    omega

theorem plain_size_le (m n : ℕ) : (grammar m n).presentationSize≤size m n := by
  unfold GeneralCFG.presentationSize size
  apply le_trans _ (Nat.le_add_left ..)
  exact Finset.sum_le_sum (fun r _ => by omega)

theorem no_size_polynomial_times_plain (C d : ℕ) :
    ∃ n>0,∀ (T : ℕ) (F : Finset (Word Bool)), T≤bound n n →
      Characteristic (extendTyping observer) (grammar n n).lang F →
      C*((grammar n n).presentationSize)^d*(T+1)<cost F := by
  obtain ⟨n,hn,hb⟩ := no_size_polynomial_times_thickness (2*C) d
  refine ⟨n,hn,fun T F hT hF => ?_⟩
  have hP : 0<2^n := Nat.pow_pos (by decide)
  have hB : T+1≤2*bound n n := by unfold bound at *; omega
  calc
    _ ≤ C*(size n n)^d*(2*bound n n) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (plain_size_le n n) _)) hB
    _ = (2*C)*(size n n)^d*bound n n := by ring
    _ < _ := hb F hF

end P13.AppendixBinary
