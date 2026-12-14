import KuriyamaMathlib.Families.WeakFCPPositiveGrammar

/-! Exact S1 yield of the positive grammar. This is a grammar
proof for arbitrary word length, not a bounded enumeration. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

def mirrorRight (s : Letter) : Word Letter := if s=hash then [] else [s]

theorem mirrorRight_erase (s : Letter) (v : Word Letter) :
    (eraseHash (s::v)).reverse=(eraseHash v).reverse++mirrorRight s := by
  by_cases h : s=hash
  · subst s
    simp [eraseHash,mirrorRight]
  · simp [eraseHash,mirrorRight,h]

theorem mirror_cons_V (s : Letter) (v : Word Letter)
    (hs : s=a ∨ s=b ∨ s=hash) (hv : v∈V) : s::v∈V := by
  intro t ht
  rcases List.mem_cons.mp ht with he | ht
  · rw [he]
    exact hs
  · exact hv t ht

theorem mirror_wrap_mem (marker s : Letter) (w : Word Letter)
    (hs : s=a ∨ s=b ∨ s=hash) (hw : w∈mirrorLang marker) :
    [s]++w++mirrorRight s∈mirrorLang marker := by
  obtain ⟨v,hv,rfl⟩ := hw
  refine ⟨s::v,mirror_cons_V s v hs hv,?_⟩
  rw [mirrorRight_erase]
  simp only [List.cons_append,List.nil_append,List.append_assoc]

theorem positive_mirror_wrap (s : Letter) (w : Word Letter)
    (hs : s=a ∨ s=b ∨ s=hash) (hw : w∈L1∪L1at) :
    [s]++w++mirrorRight s∈L1∪L1at := by
  rcases hw with h | h
  · exact Or.inl (mirror_wrap_mem dollar s w hs h)
  · exact Or.inr (mirror_wrap_mem atSign s w hs h)

def mirrorOnlyFamily (A : PositiveNT) : Set (Word Letter) :=
  if A=S1 then L1∪L1at else Set.univ

theorem mirrorOnlyFamily_closed : GrammarClosed positiveRules mirrorOnlyFamily := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  by_cases hA : A=S1
  · subst A
    change rhs∈positiveRhs S1 at hr
    simp only [positiveRhs,Finset.mem_insert,Finset.mem_singleton] at hr
    simp only [mirrorOnlyFamily,if_pos rfl]
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have he := literal_rhs_unique mirrorOnlyFamily [dollar] w hw
      rw [he]
      exact Or.inl ⟨[],by simp [V],rfl⟩
    · have he := literal_rhs_unique mirrorOnlyFamily [atSign] w hw
      rw [he]
      exact Or.inr ⟨[],by simp [V],rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes mirrorOnlyFamily S1 [a] [a] w).mp hw
      have hx' : x∈L1∪L1at := by simpa [mirrorOnlyFamily] using hx
      simpa [mirrorRight] using positive_mirror_wrap a x (Or.inl rfl) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes mirrorOnlyFamily S1 [b] [b] w).mp hw
      have hx' : x∈L1∪L1at := by simpa [mirrorOnlyFamily] using hx
      simpa [mirrorRight] using positive_mirror_wrap b x (Or.inr (Or.inl rfl)) hx'
    · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes mirrorOnlyFamily S1 [hash] [] w).mp hw
      have hx' : x∈L1∪L1at := by simpa [mirrorOnlyFamily] using hx
      simpa [mirrorRight] using positive_mirror_wrap hash x (Or.inr (Or.inr rfl)) hx'
  · simp [mirrorOnlyFamily,hA]

theorem positive_mirror_generate (marker : Letter) (hm : marker=dollar ∨ marker=atSign)
    (v : Word Letter) (hv : v∈V) :
    v++[marker]++(eraseHash v).reverse∈LeastClosedLanguage positiveRules S1 := by
  induction v with
  | nil =>
    rcases hm with rfl | rfl
    · simpa [eraseHash] using derive_literal positiveRules S1 [dollar] (by simp [positiveRules,positiveRhs])
    · simpa [eraseHash] using derive_literal positiveRules S1 [atSign] (by simp [positiveRules,positiveRhs])
  | cons s v ih =>
    have hs := hv s (by simp)
    have hv' : v∈V := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have hr : positiveRules S1 (wrapRhs S1 [s] (mirrorRight s)) := by
      rcases hs with rfl | rfl | rfl <;> simp [positiveRules,positiveRhs,mirrorRight]
    have hh := derive_wrap positiveRules S1 S1 [s] (mirrorRight s) _ hr (ih hv')
    rw [mirrorRight_erase]
    simpa only [List.cons_append,List.nil_append,List.append_assoc] using hh

theorem positive_S1_yield :
    LeastClosedLanguage positiveRules S1 = L1∪L1at := by
  apply Set.Subset.antisymm
  · intro w hw
    have h := leastClosed_subset positiveRules mirrorOnlyFamily_closed S1 hw
    simpa [mirrorOnlyFamily] using h
  · intro w hw
    rcases hw with h | h
    · obtain ⟨v,hv,rfl⟩ := h
      exact positive_mirror_generate dollar (Or.inl rfl) v hv
    · obtain ⟨v,hv,rfl⟩ := h
      exact positive_mirror_generate atSign (Or.inr rfl) v hv

end KuriyamaMathlib.WeakFCPWitness
