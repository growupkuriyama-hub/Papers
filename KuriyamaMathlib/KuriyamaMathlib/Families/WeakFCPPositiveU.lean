import KuriyamaMathlib.Families.WeakFCPPositiveT

/-! Completeness of U, using the two strictly unequal bases
E e T and T c C, then synchronized e/c wrapping. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem positive_U_left_base (n : Nat) (z : Word Letter) (hz : z∈V0) :
    powWord e (n+1)++z∈LeastClosedLanguage positiveRules U := by
  have hE : powWord e n∈LeastClosedLanguage positiveRules E := by
    rw [positive_E_yield]
    exact ⟨n,rfl⟩
  have hT : z∈LeastClosedLanguage positiveRules T := by
    rw [positive_T_yield]
    exact hz
  have hR : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl E,Sum.inr e,Sum.inl T] (powWord e n++(e::z)) := by
    exact ⟨powWord e n,e::z,rfl,hE,⟨z,rfl,⟨z,[],by simp,hT,rfl⟩⟩⟩
  have h : powWord e n++(e::z)∈LeastClosedLanguage positiveRules U :=
    leastClosed_closed positiveRules U ⟨_,by simp [positiveRules,positiveRhs],hR⟩
  rw [powWord_snoc]
  simpa only [List.append_assoc,List.singleton_append] using h

theorem positive_U_right_base (n : Nat) (z : Word Letter) (hz : z∈V0) :
    z++powWord c (n+1)∈LeastClosedLanguage positiveRules U := by
  have hC : powWord c n∈LeastClosedLanguage positiveRules C := by
    rw [positive_C_yield]
    exact ⟨n,rfl⟩
  have hT : z∈LeastClosedLanguage positiveRules T := by
    rw [positive_T_yield]
    exact hz
  have hR : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl T,Sum.inr c,Sum.inl C] (z++(c::powWord c n)) := by
    exact ⟨z,c::powWord c n,rfl,hT,⟨powWord c n,rfl,⟨powWord c n,[],by simp,hC,rfl⟩⟩⟩
  exact leastClosed_closed positiveRules U ⟨_,by simp [positiveRules,positiveRhs],hR⟩

theorem positive_U_generate (j k : Nat) (z : Word Letter) (hz : z∈V0) (hne : j≠k) :
    powWord e j++z++powWord c k∈LeastClosedLanguage positiveRules U := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (hne rfl)
    | succ k =>
      simpa only [powWord,List.replicate_zero,List.nil_append] using positive_U_right_base k z hz
  | succ j ih =>
    cases k with
    | zero =>
      simpa only [powWord,List.replicate_zero,List.append_nil] using positive_U_left_base j z hz
    | succ k =>
      have hne' : j≠k := fun he => hne (congrArg Nat.succ he)
      have h := derive_wrap positiveRules U U [e] [c] _
        (by simp [positiveRules,positiveRhs]) (ih k hne')
      rw [powWord_snoc c k]
      change ([e]++powWord e j)++z++(powWord c k++[c])∈LeastClosedLanguage positiveRules U
      simpa only [List.append_assoc] using h

theorem positive_U_complete : positiveYield U ⊆ LeastClosedLanguage positiveRules U := by
  rintro w ⟨z,hz,j,k,hne,rfl⟩
  exact positive_U_generate j k z hz hne

end KuriyamaMathlib.WeakFCPWitness
