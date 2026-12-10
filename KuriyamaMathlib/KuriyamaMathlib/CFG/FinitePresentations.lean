import KuriyamaMathlib.CFG.AllowedRefinement
import KuriyamaMathlib.CFG.KernelAugmentation

/-! Finite rule presentations and exact finite enumerations of lifted
RHSs. The semantic rule relation is retained as the source of truth. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def FiniteRulePresentation (R : MixedRules N α) : Prop :=
  ∃ P : Finset (N × List (MixedSymbol N α)), ∀ A rhs, (A,rhs) ∈ P ↔ R A rhs

theorem finiteRulePresentation_of_cover (R : MixedRules N α)
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) : FiniteRulePresentation R := by
  classical
  refine ⟨P.filter (fun p => R p.1 p.2),?_⟩
  intro A rhs
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨hP A rhs h,h⟩⟩

noncomputable def liftedRhsSet (ok : N → M → Prop) [Fintype (AllowedNT ok)] :
    List (MixedSymbol N α) → Finset (List (MixedSymbol (AllowedNT ok) α))
  | [] => {[]}
  | Sum.inr a::r => by
    classical
    exact (liftedRhsSet ok r).image (fun t => Sum.inr a::t)
  | Sum.inl A::r => by
    classical
    exact (Finset.univ : Finset (AllowedNT ok)).biUnion
      (fun B => (liftedRhsSet ok r).image (fun t => Sum.inl B::t))

theorem liftedRhsSet_covers (ok : N → M → Prop) [Fintype (AllowedNT ok)]
    (rhs : List (MixedSymbol (AllowedNT ok) α)) :
    rhs ∈ liftedRhsSet ok (rhs.map allowedErase) := by
  classical
  induction rhs with
  | nil => simp [liftedRhsSet]
  | cons s rhs ih =>
    cases s with
    | inr a =>
      simp only [List.map_cons,allowedErase,liftedRhsSet]
      exact Finset.mem_image.mpr ⟨rhs,ih,rfl⟩
    | inl A =>
      simp only [List.map_cons,allowedErase,liftedRhsSet]
      exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,Finset.mem_image.mpr ⟨rhs,ih,rfl⟩⟩

theorem allowedRules_finite (R : MixedRules N α) (obs : Word α → M)
    (e : M) (mul : M → M → M) (ok : N → M → Prop)
    [Fintype (AllowedNT ok)] (hR : FiniteRulePresentation R) :
    FiniteRulePresentation (allowedRules R obs e mul ok) := by
  classical
  obtain ⟨P,hP⟩ := hR
  let Q := P.biUnion (fun p =>
    (Finset.univ : Finset (AllowedNT ok)).product (liftedRhsSet ok p.2))
  apply finiteRulePresentation_of_cover _ Q
  intro A rhs hr
  exact Finset.mem_biUnion.mpr ⟨(A.val.1,rhs.map allowedErase),
    (hP _ _).mpr hr.1,
    Finset.mem_product.mpr ⟨Finset.mem_univ _,liftedRhsSet_covers ok rhs⟩⟩

theorem addKernelRules_finite [Fintype N] (R : MixedRules N α)
    (K : N → Finset (Word α)) (hR : FiniteRulePresentation R) :
    FiniteRulePresentation (addKernelRules R (fun A => ↑(K A))) := by
  classical
  obtain ⟨P,hP⟩ := hR
  let Q := (Finset.univ : Finset N).biUnion
    (fun A => (K A).image (fun w => (A,w.map (Sum.inr : α → MixedSymbol N α))))
  apply finiteRulePresentation_of_cover _ (P ∪ Q)
  intro A rhs hr
  rcases hr with hr | ⟨w,hw,rfl⟩
  · exact Finset.mem_union_left _ ((hP _ _).mpr hr)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨A,Finset.mem_univ _,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩)

end KuriyamaMathlib
