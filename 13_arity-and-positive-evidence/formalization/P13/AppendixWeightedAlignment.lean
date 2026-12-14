import P13.Arity
import Mathlib.Data.Nat.ModEq

/-! The common arithmetic principle for Appendix A.6--A.7:
a divisibility-chain alphabet aligns a factor at one residue
of its maximal weight. -/
namespace P13.WeightedAlignment
open P11.FixedTyping

variable {A : Type*} (v : A→ℕ)

def total (w : List A) : ℕ := (w.map v).sum

def Aligned : ℕ→List A→Prop
  | _, [] => True
  | b, a::w => v a ∣ b ∧ Aligned (b+v a) w

theorem total_append (u w : List A) : total v (u++w)=total v u+total v w := by
  simp [total,List.sum_append]

theorem aligned_append (b : ℕ) (u w : List A) :
    Aligned v b (u++w) ↔ Aligned v b u ∧ Aligned v (b+total v u) w := by
  induction u generalizing b with
  | nil => simp [Aligned,total]
  | cons a u ih =>
    simp only [List.cons_append,Aligned,ih,total,List.map_cons,List.sum_cons,and_assoc,Nat.add_assoc]

def largest (w : List A) : ℕ := (w.map v).foldr max 0

theorem le_largest {w : List A} {a : A} (ha : a∈w) : v a≤largest v w := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    change v a≤max (v x) (largest v w)
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

theorem largest_attained {w : List A} (h : w≠[]) :
    ∃ a∈w,v a=largest v w := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a w ih =>
    by_cases hw : w=[]
    · subst w; exact ⟨a,List.mem_cons_self,by simp [largest]⟩
    · obtain ⟨b,hB,hv⟩ := ih hw
      by_cases hW : largest v w≤v a
      · exact ⟨a,List.mem_cons_self,(max_eq_left hW).symm⟩
      · exact ⟨b,List.mem_cons_of_mem _ hB,hv.trans (max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hW))).symm⟩

theorem all_divide_max (pos : ∀ a,0<v a) (chain : ∀ a b,v a∣v b ∨ v b∣v a)
    {w : List A} {a : A} (ha : a∈w) : v a∣largest v w := by
  obtain ⟨b,hb,he⟩ := largest_attained v (List.ne_nil_of_mem ha)
  rw [←he]
  rcases chain a b with h|h
  · exact h
  · have h1 := le_largest v ha
    rw [←he] at h1
    exact (Nat.le_antisymm h1 (Nat.le_of_dvd (pos a) h)).symm ▸ dvd_rfl

theorem aligned_mod {w : List A} {K b b' : ℕ}
    (hm : b ≡ b' [MOD K]) (hDiv : ∀ a∈w,v a∣K) :
    Aligned v b w ↔ Aligned v b' w := by
  induction w generalizing b b' with
  | nil => exact Iff.rfl
  | cons a w ih =>
    have hEq : b ≡ b' [MOD v a] := hm.of_dvd (hDiv a List.mem_cons_self)
    have hd : v a∣b ↔ v a∣b' := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
      rw [show b%v a=b'%v a from hEq]
    exact and_congr hd (ih (hm.add_right _) (fun c hc => hDiv c (List.mem_cons_of_mem _ hc)))

theorem same_residue {w : List A} {b b' K : ℕ} {a : A}
    (ha : a∈w) (hA : v a=K) (hB : Aligned v b w) (hB' : Aligned v b' w) :
    b ≡ b' [MOD K] := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  have hv := ((aligned_append v b l _).mp hB).2.1
  have hv' := ((aligned_append v b' l _).mp hB').2.1
  rw [hA] at hv hv'
  have he : b+total v l ≡ b'+total v l [MOD K] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd hv,Nat.mod_eq_zero_of_dvd hv']
  exact Nat.ModEq.add_right_cancel' _ he

def weightedLanguage (T : ℕ) : Set (Word A) :=
  {w | total v w.toList=T ∧ Aligned v 0 w.toList}

theorem solve_exchange {u w : List A} (pos : ∀ a,0<v a) (chain : ∀ a b,v a∣v b ∨ v b∣v a)
    {b b' : ℕ} (hne : u≠[]) (hMax : largest v u=largest v w)
    (hU : Aligned v b u) (hW : Aligned v b w) (hU' : Aligned v b' u) :
    Aligned v b' w := by
  obtain ⟨a,ha,hA⟩ := largest_attained v hne
  have he : b ≡ b' [MOD largest v w] := same_residue v ha (hA.trans hMax) hU hU'
  exact (aligned_mod v he (fun c hc => all_divide_max v pos chain hc)).mp hW

theorem splice_exact {p x r : Word A} {T : ℕ} :
    p*x*r ∈ weightedLanguage v T ↔
      total v p.toList + total v x.toList + total v r.toList=T ∧
      Aligned v 0 p.toList ∧ Aligned v (total v p.toList) x.toList ∧
        Aligned v (total v p.toList+total v x.toList) r.toList := by
  simp only [weightedLanguage,Set.mem_setOf_eq,FreeMonoid.toList_mul,total_append,aligned_append,
    zero_add,and_assoc]

theorem weighted_substitution {S : Type*} [Semigroup S] (s : PosWord A→ₙ* S)
    (pos : ∀ a,0<v a) (chain : ∀ a b,v a∣v b ∨ v b∣v a)
    (obs : ∀ x y : PosWord A,s x=s y → largest v x.val.toList=largest v y.val.toList)
    (T : ℕ) : SubOne (weightedLanguage v T) s := by
  intro x y hType
  rintro ⟨p,r,hX,hY⟩
  have he := obs x y hType
  obtain ⟨hXl,_,hXA,_⟩ := (splice_exact v).mp hX
  obtain ⟨hYl,_,hYA,_⟩ := (splice_exact v).mp hY
  have hWeight : total v x.val.toList=total v y.val.toList := by omega
  have hx : x.val.toList≠[] := fun h => x.property (FreeMonoid.toList.injective h)
  have hy : y.val.toList≠[] := fun h => y.property (FreeMonoid.toList.injective h)
  intro u z
  rw [splice_exact,splice_exact]
  constructor
  · rintro ⟨hL,hU,hB,hZ⟩
    exact ⟨by rwa [←hWeight],hU,solve_exchange v pos chain hx he hXA hYA hB,by rwa [←hWeight]⟩
  · rintro ⟨hL,hU,hB,hZ⟩
    exact ⟨by rwa [hWeight],hU,solve_exchange v pos chain hy he.symm hYA hXA hB,by rwa [hWeight]⟩

end P13.WeightedAlignment
