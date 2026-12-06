import P10.RectangularLayer
import P10.ReesAdjacent

namespace P10

noncomputable def ReesIdealChart.rectangularQuotient {A G I J : Type}
    [Semigroup A] [Group G] [Nonempty I] [Nonempty J] {K : Set A}
    (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) :
    RectangularChart (C.outerCongruence hK).quotAlg I J := by
  classical
  let e := C.outerCongruence hK
  let f (p : I × J) := e.toQuot (C.element (p.1,1,p.2))
  have heq (i : I) (l : J) (g : G) : e.toQuot (C.element (i,g,l)) = f (i,l) :=
    e.toQuot_eq.mpr (Or.inr ⟨i,l,g,1,rfl,rfl⟩)
  have hp (x y : A) : binaryEval e.quotAlg (e.toQuot x) (e.toQuot y) = e.toQuot (x*y) := by
    have he : ![e.toQuot x,e.toQuot y] = fun i => e.toQuot (![x,y] i) := by
      funext i
      have hi : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
      rcases hi i with rfl | rfl <;> rfl
    change e.quotAlg.op none _ = _
    rw [he,e.op_toQuot]
    rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · rintro ⟨i,l⟩ ⟨i',l'⟩ h
    have hr : C.outerRelation (C.element (i,1,l)) (C.element (i',1,l')) := e.toQuot_eq.mp h
    rcases hr with he | ⟨j,k,g,g',h,h'⟩
    · have hh := C.injective he
      exact Prod.ext (congrArg (fun p : I × G × J => p.1) hh) (congrArg (fun p : I × G × J => p.2.2) hh)
    · have hl := C.injective h
      have hr := C.injective h'
      exact Prod.ext ((congrArg (fun p : I × G × J => p.1) hl).symm.trans (congrArg (fun p : I × G × J => p.1) hr))
        ((congrArg (fun p : I × G × J => p.2.2) hl).symm.trans
          (congrArg (fun p : I × G × J => p.2.2) hr))
  · intro s
    obtain ⟨x,rfl⟩ := e.toQuot_surjective s
    obtain ⟨F,φ,h⟩ := C.left_translation hK (Classical.arbitrary I) (Classical.arbitrary J) x
    refine ⟨F,fun i l => ?_⟩
    change binaryEval e.quotAlg (e.toQuot x) (e.toQuot (C.element (i,1,l))) = _
    rw [hp,h]
    exact heq _ _ _
  · intro s
    obtain ⟨x,rfl⟩ := e.toQuot_surjective s
    obtain ⟨F,φ,h⟩ := C.right_translation hK (Classical.arbitrary I) (Classical.arbitrary J) x
    refine ⟨F,fun i l => ?_⟩
    change binaryEval e.quotAlg (e.toQuot (C.element (i,1,l))) (e.toQuot x) = _
    rw [hp,h]
    exact heq _ _ _
  · intro i l j m
    change binaryEval e.quotAlg (e.toQuot (C.element (i,1,l)))
      (e.toQuot (C.element (j,1,m))) = _
    rw [hp,C.product]
    exact heq _ _ _

theorem ReesIdealChart.rectangularQuotient_spec {A G I J : Type}
    [Semigroup A] [Group G] [Nonempty I] [Nonempty J] {K : Set A}
    (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) :
    let e := C.outerCongruence hK
    ∃ E : ObserverCongruence e.quotAlg, E.LinearAbelian ∧
      ∀ x y, E.eqv.r (e.toQuot x) (e.toQuot y) ↔ (hK.reesCongruence).eqv.r x y := by
  intro e
  let R := C.rectangularQuotient hK
  have he (x : A) : e.toQuot x ∈ Set.range R.element ↔ x ∈ K := by
    constructor
    · rintro ⟨⟨i,l⟩,h⟩
      have hc : e.toQuot (C.element (i,1,l)) = e.toQuot x := h
      have hm : C.element (i,1,l) ∈ K := (C.coordinates _).mpr ⟨_,rfl⟩
      rcases C.outer_le_ideal hK _ _ (e.toQuot_eq.mp hc) with h | h
      · exact h ▸ hm
      · exact h.2
    · intro hx
      obtain ⟨⟨i,g,l⟩,rfl⟩ := (C.coordinates _).mp hx
      exact ⟨(i,l),e.toQuot_eq.mpr (Or.inr ⟨i,l,1,g,rfl,rfl⟩)⟩
  refine ⟨R.congruence,R.linearAbelian,fun x y => ?_⟩
  change (e.toQuot x=e.toQuot y ∨
    e.toQuot x ∈ Set.range R.element ∧ e.toQuot y ∈ Set.range R.element) ↔ _
  rw [he,he,e.toQuot_eq]
  constructor
  · rintro (h | h)
    · exact C.outer_le_ideal hK _ _ h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

end P10
