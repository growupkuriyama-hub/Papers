import KuriyamaMathlib.Families.WeakFCPPositiveU

/-! Completeness for S45: the two percent-terminated bases,
arbitrary V prefix and arbitrary f suffix. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem positive_S45_L4_base (z : Word Letter) (hz : z∈V0) (k : Nat) :
    [dollar]++z++powWord c k++[percent]∈LeastClosedLanguage positiveRules S45 := by
  have hT : z∈LeastClosedLanguage positiveRules T := by
    rw [positive_T_yield]
    exact hz
  have hC : powWord c k∈LeastClosedLanguage positiveRules C := by
    rw [positive_C_yield]
    exact ⟨k,rfl⟩
  have hr : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inr dollar,Sum.inl T,Sum.inl C,Sum.inr percent]
      (dollar::(z++(powWord c k++[percent]))) := by
    exact ⟨_,rfl,⟨z,_,rfl,hT,⟨powWord c k,[percent],rfl,hC,⟨[],rfl,rfl⟩⟩⟩⟩
  have h := leastClosed_closed positiveRules S45
    ⟨_,by simp [positiveRules,positiveRhs],hr⟩
  simpa only [List.append_assoc,List.singleton_append] using h

theorem positive_S45_L5_base (z : Word Letter) (hz : z∈V0)
    (i j k : Nat) (hne : j≠k) :
    powWord c i++powWord d i++powWord e j++z++powWord c k++[percent]
      ∈LeastClosedLanguage positiveRules S45 := by
  have hH : powWord c i++powWord d i∈LeastClosedLanguage positiveRules H := by
    rw [positive_H_yield]
    exact ⟨i,rfl⟩
  have hU := positive_U_generate j k z hz hne
  have hr : RhsRealizes (LeastClosedLanguage positiveRules)
      [Sum.inl H,Sum.inl U,Sum.inr percent]
      ((powWord c i++powWord d i)++((powWord e j++z++powWord c k)++[percent])) := by
    exact ⟨_,_,rfl,hH,⟨_,[percent],rfl,hU,⟨[],rfl,rfl⟩⟩⟩
  have h := leastClosed_closed positiveRules S45
    ⟨_,by simp [positiveRules,positiveRhs],hr⟩
  simpa only [List.append_assoc] using h

theorem positive_S45_prefix (v x : Word Letter) (hv : v∈V)
    (hx : x∈LeastClosedLanguage positiveRules S45) :
    v++x∈LeastClosedLanguage positiveRules S45 := by
  induction v with
  | nil => exact hx
  | cons s v ih =>
    have hs := hv s (by simp)
    have hv' : v∈V := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have hr : positiveRules S45 (wrapRhs S45 [s] []) := by
      rcases hs with rfl | rfl | rfl <;> simp [positiveRules,positiveRhs]
    have h := derive_wrap positiveRules S45 S45 [s] [] _ hr (ih hv')
    simpa only [List.singleton_append,List.append_nil,List.cons_append] using h

theorem positive_S45_suffix (x : Word Letter)
    (hx : x∈LeastClosedLanguage positiveRules S45) (l : Nat) :
    x++powWord f l∈LeastClosedLanguage positiveRules S45 := by
  induction l with
  | zero => simpa [powWord] using hx
  | succ l ih =>
    have h := derive_wrap positiveRules S45 S45 [] [f] _
      (by simp [positiveRules,positiveRhs]) ih
    rw [powWord_snoc]
    simpa only [List.nil_append,List.append_assoc] using h

theorem positive_S45_complete : positiveYield S45 ⊆ LeastClosedLanguage positiveRules S45 := by
  intro w hw
  change w∈L4∪L5 at hw
  rcases hw with h | h
  · obtain ⟨v,hv,z,hz,k,l,rfl⟩ := h
    have h := positive_S45_suffix _
      (positive_S45_prefix v _ hv (positive_S45_L4_base z hz k)) l
    simpa only [List.append_assoc] using h
  · obtain ⟨v,hv,z,hz,i,j,k,l,hne,rfl⟩ := h
    have h := positive_S45_suffix _
      (positive_S45_prefix v _ hv (positive_S45_L5_base z hz i j k hne)) l
    simpa only [List.append_assoc] using h

end KuriyamaMathlib.WeakFCPWitness
