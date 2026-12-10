import KuriyamaMathlib.Families.WeakFCPPositiveBlocks

/-! Exact yield of the arbitrary binary-word nonterminal T. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

def binaryOnlyFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=T then V0 else Set.univ

theorem binaryOnlyFamily_closed : GrammarClosed positiveRules binaryOnlyFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=T
  · subst A
    change rhs∈positiveRhs T at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    simp only [binaryOnlyFamily,if_pos rfl]
    rcases hr with rfl | rfl | rfl
    · have he : w=[] := hw
      rw [he]
      simp [V0]
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes binaryOnlyFamily T [] [a] w).mp hw
      have hx' : x∈V0 := by simpa [binaryOnlyFamily] using hx
      simpa using V0_append x [a] hx' (by simp [V0])
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes binaryOnlyFamily T [] [b] w).mp hw
      have hx' : x∈V0 := by simpa [binaryOnlyFamily] using hx
      simpa using V0_append x [b] hx' (by simp [V0])
  · simp [binaryOnlyFamily,hA]

theorem positive_T_generate_reverse (w : Word Letter) (hw : w∈V0) :
    w.reverse∈LeastClosedLanguage positiveRules T := by
  induction w with
  | nil => exact derive_literal positiveRules T [] (by simp [positiveRules,positiveRhs])
  | cons s w ih =>
    have hs := hw s (by simp)
    have hw' : w∈V0 := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    have hr : positiveRules T (wrapRhs T [] [s]) := by
      rcases hs with rfl | rfl <;> simp [positiveRules,positiveRhs]
    have h := derive_wrap positiveRules T T [] [s] w.reverse hr (ih hw')
    simpa only [List.nil_append,List.reverse_cons] using h

theorem positive_T_yield : LeastClosedLanguage positiveRules T=positiveYield T := by
  change LeastClosedLanguage positiveRules T=V0
  apply Set.Subset.antisymm
  · intro w hw
    have h := leastClosed_subset positiveRules binaryOnlyFamily_closed T hw
    simpa [binaryOnlyFamily] using h
  · intro w hw
    have hrev : w.reverse∈V0 := fun s hs => hw s (List.mem_reverse.mp hs)
    simpa only [List.reverse_reverse] using positive_T_generate_reverse w.reverse hrev

end KuriyamaMathlib.WeakFCPWitness
