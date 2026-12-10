import KuriyamaMathlib.Families.WeakFCPPositiveQ

/-! Exact F yield: a balanced first block, a hash, then an arbitrary
word over the three-letter alphabet. No bounded enumeration. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem positive_F_generate_reverse (u v : Word Letter) (hu : u∈Balanced)
    (hv : v∈V) : u++[hash]++v.reverse∈LeastClosedLanguage positiveRules F := by
  induction v with
  | nil =>
    have hQ : u∈LeastClosedLanguage positiveRules Q := by
      rw [positive_Q_yield]
      exact hu
    simpa using derive_wrap positiveRules F Q [] [hash] u
      (by simp [positiveRules,positiveRhs]) hQ
  | cons s v ih =>
    have hs := hv s (by simp)
    have hv' : v∈V := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have hr : positiveRules F (wrapRhs F [] [s]) := by
      rcases hs with rfl | rfl | rfl <;> simp [positiveRules,positiveRhs]
    have h := derive_wrap positiveRules F F [] [s] _ hr (ih hv')
    simpa only [List.nil_append,List.reverse_cons,List.append_assoc] using h

theorem positive_F_complete : positiveYield F ⊆ LeastClosedLanguage positiveRules F := by
  rintro w ⟨u,hu,v,hv,rfl⟩
  have hv' : v.reverse∈V := fun t ht => hv t (List.mem_reverse.mp ht)
  simpa only [List.reverse_reverse] using positive_F_generate_reverse u v.reverse hu hv'

def hashBlockFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=F then positiveYield F else LeastClosedLanguage positiveRules A

theorem hashBlockFamily_subset (A : PositiveNT) :
    hashBlockFamily A ⊆ LeastClosedLanguage positiveRules A := by
  by_cases h : A=F
  · subst A
    simpa [hashBlockFamily] using positive_F_complete
  · simp [hashBlockFamily,h]

theorem hashBlock_append (s : Letter) (hs : s=a ∨ s=b ∨ s=hash)
    {x : Word Letter} (hx : x∈positiveYield F) : x++[s]∈positiveYield F := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hx
  have hs' : [s]∈V := by
    intro t ht
    have he : t=s := by simpa using ht
    rwa [he]
  exact ⟨u,hu,v++[s],V_append _ _ hv hs',by simp only [List.append_assoc]⟩

theorem hashBlockFamily_closed : GrammarClosed positiveRules hashBlockFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=F
  · subst A
    change rhs∈positiveRhs F at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    change w∈hashBlockFamily F
    simp only [hashBlockFamily,if_pos rfl]
    rcases hr with rfl | rfl | rfl | rfl
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes hashBlockFamily Q [] [hash] w).mp hw
      have hx' := hashBlockFamily_subset Q hx
      rw [positive_Q_yield] at hx'
      exact ⟨x,hx',[],by simp [V],by simp⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes hashBlockFamily F [] [a] w).mp hw
      have hx' : x∈positiveYield F := by simpa [hashBlockFamily] using hx
      simpa using hashBlock_append a (Or.inl rfl) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes hashBlockFamily F [] [b] w).mp hw
      have hx' : x∈positiveYield F := by simpa [hashBlockFamily] using hx
      simpa using hashBlock_append b (Or.inr (Or.inl rfl)) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes hashBlockFamily F [] [hash] w).mp hw
      have hx' : x∈positiveYield F := by simpa [hashBlockFamily] using hx
      simpa using hashBlock_append hash (Or.inr (Or.inr rfl)) hx'
  · have h := leastClosed_closed positiveRules A
      ⟨rhs,hr,rhsRealizes_mono hashBlockFamily_subset hw⟩
    simpa [hashBlockFamily,hA] using h

theorem positive_F_yield : LeastClosedLanguage positiveRules F=positiveYield F := by
  apply Set.Subset.antisymm _ positive_F_complete
  intro w hw
  have h := leastClosed_subset positiveRules hashBlockFamily_closed F hw
  simpa [hashBlockFamily] using h

end KuriyamaMathlib.WeakFCPWitness
