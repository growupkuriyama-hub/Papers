import P13.ForestJSuffix

/-! Exact finite-set charges for the remaining outer height argument.
Each allowable left/right cut colour is a nonempty H-class. The
classes are disjoint unless equal. Strictly higher suffixes charge
only the strict part of the original J-upset. -/
namespace P13.OneHole.ForestGreen

variable {M : Type*} [Monoid M] [Fintype M]

noncomputable def upperSet (a : M) : Finset M := by
  classical
  exact Finset.univ.filter (LeJ a)

noncomputable def strictlyUpperSet (a : M) : Finset M := by
  classical
  exact Finset.univ.filter (StrictAbove a)

noncomputable def jClass (a : M) : Finset M := by
  classical
  exact Finset.univ.filter (SameJ a)

noncomputable def cutClass (left right : M) : Finset M := by
  classical
  exact Finset.univ.filter (fun e => SameLeft e left ∧ SameRight e right)

theorem mem_upperSet {a b : M} : b∈upperSet a ↔ LeJ a b := by
  classical
  simp [upperSet]

theorem mem_strictlyUpperSet {a b : M} : b∈strictlyUpperSet a ↔ StrictAbove a b := by
  classical
  simp [strictlyUpperSet]

theorem mem_jClass {a b : M} : b∈jClass a ↔ SameJ a b := by
  classical
  simp [jClass]

theorem mem_cutClass {e l r : M} : e∈cutClass l r ↔ SameLeft e l ∧ SameRight e r := by
  classical
  simp [cutClass]

theorem higher_upper_subset {a b : M} (h : StrictAbove a b) :
    upperSet b ⊆ strictlyUpperSet a := by
  intro z hz
  have hz := mem_upperSet.mp hz
  exact mem_strictlyUpperSet.mpr ⟨green_trans h.1 hz,fun hza => h.2 (green_trans hz hza)⟩

variable [DecidableEq M] in
theorem upper_partition (a : M) :
    Disjoint (strictlyUpperSet a) (jClass a) ∧ strictlyUpperSet a ∪ jClass a = upperSet a := by
  classical
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro z h₁ h₂
    exact (mem_strictlyUpperSet.mp h₁).2 (mem_jClass.mp h₂).2
  · ext z
    simp only [Finset.mem_union,mem_strictlyUpperSet,mem_jClass,mem_upperSet,StrictAbove,SameJ]
    tauto

variable [DecidableEq M] in
theorem upper_card (a : M) : (strictlyUpperSet a).card+(jClass a).card=(upperSet a).card := by
  classical
  rw [←Finset.card_union_of_disjoint (upper_partition a).1,(upper_partition a).2]

theorem cutClass_nonempty {l r : M} (h : SameJ l r) : (cutClass l r).Nonempty := by
  obtain ⟨e,hL,hR⟩ := exists_cut_class h
  exact ⟨e,mem_cutClass.mpr ⟨hL,hR⟩⟩

theorem cutClass_subset {a l r : M} (h : SameJ a l) : cutClass l r⊆jClass a := by
  intro e he
  have hL := (mem_cutClass.mp he).1
  exact mem_jClass.mpr ⟨green_trans h.1 (left_leJ hL.2),green_trans (left_leJ hL.1) h.2⟩

theorem cutClass_exact {a l r e : M} (he : a∈cutClass l r) :
    e∈cutClass l r ↔ SameH e a := by
  rw [mem_cutClass] at he ⊢
  exact ⟨fun h => ⟨sameRight_trans h.2 he.2.symm,sameLeft_trans h.1 he.1.symm⟩,
    fun h => ⟨sameLeft_trans h.2 he.1,sameRight_trans h.1 he.2⟩⟩

theorem cutClass_equal_or_disjoint (l r l' r' : M) :
    cutClass l r=cutClass l' r' ∨ Disjoint (cutClass l r) (cutClass l' r') := by
  classical
  by_cases h : Disjoint (cutClass l r) (cutClass l' r')
  · exact .inr h
  · obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp h
    exact .inl (Finset.ext fun e => (cutClass_exact ha).trans (cutClass_exact ha').symm)

open scoped BigOperators in
theorem cut_palette_charge (a : M) (P : Finset (Finset M))
    (h : ∀ U∈P,∃ l r,SameJ a l ∧ U=cutClass l r) :
    (∑ U ∈ P,U.card)≤(jClass a).card := by
  classical
  have hD : (↑P : Set (Finset M)).PairwiseDisjoint id := by
    intro U hU W hW hne
    obtain ⟨l,r,_,rfl⟩ := h U hU
    obtain ⟨l',r',_,rfl⟩ := h W hW
    exact (cutClass_equal_or_disjoint _ _ _ _).resolve_left hne
  change (∑ U ∈ P,(id U).card)≤_
  rw [←Finset.card_biUnion hD]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨l,r,hJ,rfl⟩ := h U hU
  exact cutClass_subset hJ hx

end P13.OneHole.ForestGreen
