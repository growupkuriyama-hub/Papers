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


/-- Replace U by its proposed language, keeping all other actual
least-closed yields. Completeness already gives inclusion in the
actual yields, so non-U rules remain sound. -/
def unequalFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=U then positiveYield U else LeastClosedLanguage positiveRules A

theorem unequalFamily_subset (A : PositiveNT) :
    unequalFamily A ⊆ LeastClosedLanguage positiveRules A := by
  by_cases h : A=U
  · subst A
    simpa [unequalFamily] using positive_U_complete
  · simp [unequalFamily,h]

theorem unequalFamily_closed : GrammarClosed positiveRules unequalFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=U
  · subst A
    change rhs∈positiveRhs U at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈unequalFamily U
    simp only [unequalFamily,if_pos rfl]
    rcases hr with rfl | rfl | rfl
    · obtain ⟨p,y,rfl,hp,hy⟩ := hw
      obtain ⟨v,rfl,hv⟩ := hy
      obtain ⟨z,t,rfl,hz,ht⟩ := hv
      have ht' : t=[] := ht
      subst t
      have hp' := unequalFamily_subset E hp
      have hz' := unequalFamily_subset T hz
      rw [positive_E_yield] at hp'
      rw [positive_T_yield] at hz'
      obtain ⟨n,rfl⟩ := hp'
      refine ⟨z,hz',n+1,0,by omega,?_⟩
      rw [powWord_snoc e n]
      simp only [powWord,List.replicate_zero,List.append_nil,List.singleton_append,List.append_assoc]
    · obtain ⟨z,y,rfl,hz,hy⟩ := hw
      obtain ⟨v,rfl,hv⟩ := hy
      obtain ⟨p,t,rfl,hp,ht⟩ := hv
      have ht' : t=[] := ht
      subst t
      have hp' := unequalFamily_subset C hp
      have hz' := unequalFamily_subset T hz
      rw [positive_C_yield] at hp'
      rw [positive_T_yield] at hz'
      obtain ⟨n,rfl⟩ := hp'
      exact ⟨z,hz',0,n+1,by omega,by simp [powWord,List.replicate_succ]⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes unequalFamily U [e] [c] w).mp hw
      have hx' : x∈positiveYield U := by simpa [unequalFamily] using hx
      obtain ⟨z,hz,j,k,hne,rfl⟩ := hx'
      refine ⟨z,hz,j+1,k+1,by omega,?_⟩
      rw [powWord_snoc c k]
      change [e]++(powWord e j++z++powWord c k)++[c]=
        ([e]++powWord e j)++z++(powWord c k++[c])
      simp only [List.append_assoc]
  · have h := leastClosed_closed positiveRules A
      ⟨rhs,hr,rhsRealizes_mono unequalFamily_subset hw⟩
    simpa [unequalFamily,hA] using h

theorem positive_U_yield : LeastClosedLanguage positiveRules U=positiveYield U := by
  apply Set.Subset.antisymm _ positive_U_complete
  intro w hw
  have h := leastClosed_subset positiveRules unequalFamily_closed U hw
  simpa [unequalFamily] using h

end KuriyamaMathlib.WeakFCPWitness
