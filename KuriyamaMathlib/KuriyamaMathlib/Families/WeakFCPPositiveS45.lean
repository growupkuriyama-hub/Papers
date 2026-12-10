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
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using h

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
    simpa only [List.singleton_append,List.append_nil,List.cons_append,List.nil_append] using h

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


def percentFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=S45 then positiveYield S45 else LeastClosedLanguage positiveRules A

theorem percentFamily_subset (A : PositiveNT) :
    percentFamily A ⊆ LeastClosedLanguage positiveRules A := by
  by_cases h : A=S45
  · subst A
    simpa [percentFamily] using positive_S45_complete
  · simp [percentFamily,h]

theorem percent_prefix_mem (s : Letter) (hs : s=a ∨ s=b ∨ s=hash)
    {x : Word Letter} (hx : x∈L4∪L5) : [s]++x∈L4∪L5 := by
  have hs' : [s]∈V := by
    intro t ht
    have he : t=s := by simpa using ht
    rwa [he]
  rcases hx with h | h
  · obtain ⟨v,hv,z,hz,k,l,rfl⟩ := h
    exact Or.inl ⟨[s]++v,V_append _ _ hs' hv,z,hz,k,l,by simp only [List.append_assoc]⟩
  · obtain ⟨v,hv,z,hz,i,j,k,l,hne,rfl⟩ := h
    exact Or.inr ⟨[s]++v,V_append _ _ hs' hv,z,hz,i,j,k,l,hne,by simp only [List.append_assoc]⟩

theorem percent_suffix_mem {x : Word Letter} (hx : x∈L4∪L5) : x++[f]∈L4∪L5 := by
  rcases hx with h | h
  · obtain ⟨v,hv,z,hz,k,l,rfl⟩ := h
    exact Or.inl ⟨v,hv,z,hz,k,l+1,by rw [powWord_snoc]; simp only [List.append_assoc]⟩
  · obtain ⟨v,hv,z,hz,i,j,k,l,hne,rfl⟩ := h
    exact Or.inr ⟨v,hv,z,hz,i,j,k,l+1,hne,by rw [powWord_snoc]; simp only [List.append_assoc]⟩

theorem percentFamily_closed : GrammarClosed positiveRules percentFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=S45
  · subst A
    change rhs∈positiveRhs S45 at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈percentFamily S45
    simp only [percentFamily,if_pos rfl]
    change w∈L4∪L5
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v,rfl,hv⟩ := hw
      obtain ⟨z,y,rfl,hz,hy⟩ := hv
      obtain ⟨p,t,rfl,hp,ht⟩ := hy
      obtain ⟨q,rfl,hq⟩ := ht
      have hq' : q=[] := hq
      subst q
      have hz' := percentFamily_subset T hz
      have hp' := percentFamily_subset C hp
      rw [positive_T_yield] at hz'
      rw [positive_C_yield] at hp'
      obtain ⟨k,rfl⟩ := hp'
      exact Or.inl ⟨[],by simp [V],z,hz',k,0,by simp [powWord,List.append_assoc]⟩
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨v,t,rfl,hv,ht⟩ := hy
      obtain ⟨q,rfl,hq⟩ := ht
      have hq' : q=[] := hq
      subst q
      have hp' := percentFamily_subset H hp
      have hv' := percentFamily_subset U hv
      rw [positive_H_yield] at hp'
      rw [positive_U_yield] at hv'
      obtain ⟨i,rfl⟩ := hp'
      obtain ⟨z,hz,j,k,hne,rfl⟩ := hv'
      exact Or.inr ⟨[],by simp [V],z,hz,i,j,k,0,hne,by simp [powWord,List.append_assoc]⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes percentFamily S45 [a] [] w).mp hw
      have hx' : x∈L4∪L5 := by simpa [percentFamily,positiveYield] using hx
      simpa using percent_prefix_mem a (Or.inl rfl) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes percentFamily S45 [b] [] w).mp hw
      have hx' : x∈L4∪L5 := by simpa [percentFamily,positiveYield] using hx
      simpa using percent_prefix_mem b (Or.inr (Or.inl rfl)) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes percentFamily S45 [hash] [] w).mp hw
      have hx' : x∈L4∪L5 := by simpa [percentFamily,positiveYield] using hx
      simpa using percent_prefix_mem hash (Or.inr (Or.inr rfl)) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes percentFamily S45 [] [f] w).mp hw
      have hx' : x∈L4∪L5 := by simpa [percentFamily,positiveYield] using hx
      simpa using percent_suffix_mem hx'
  · have h := leastClosed_closed positiveRules A
      ⟨rhs,hr,rhsRealizes_mono percentFamily_subset hw⟩
    simpa [percentFamily,hA] using h

theorem positive_S45_yield : LeastClosedLanguage positiveRules S45=positiveYield S45 := by
  apply Set.Subset.antisymm _ positive_S45_complete
  intro w hw
  have h := leastClosed_subset positiveRules percentFamily_closed S45 hw
  simpa [percentFamily] using h

end KuriyamaMathlib.WeakFCPWitness
