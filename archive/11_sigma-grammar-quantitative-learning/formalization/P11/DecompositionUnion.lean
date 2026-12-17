import P11.CompileReconstruction
import P11.Characteristic
import Mathlib.Data.Finset.Sort

namespace P11
namespace CoverFamily

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {ops : Set (TypedOp O B h)} {obs : S}

/-- Per-example syntax extraction. Each output is certified legal. Lists
    may contain duplicates, including extensionally equal contexts. -/
structure LocalLists (ops : Set (TypedOp O B h)) (obs : S) where
  values : O obs → (i : S) → List {x : O i // Generated ops i x}
  contexts : O obs → (i : S) → List {c : O i → O obs // LinearContext ops i obs c}
  operations : O obs → List {f : TypedOp O B h // f ∈ ops}

namespace LocalLists
variable (P : LocalLists ops obs)

def candidates (D : Set (O obs)) : Candidates ops obs where
  sub i := {x | ∃ d ∈ D, ∃ a ∈ P.values d i, a.val = x}
  subGen := by
    rintro i x ⟨d,_,a,_,rfl⟩
    exact a.property
  con i := {c | ∃ d ∈ D, ∃ a ∈ P.contexts d i, a.val = c}
  conTerm := by
    rintro i c ⟨d,_,a,_,rfl⟩
    exact a.property
  funs := {f | ∃ d ∈ D, ∃ a ∈ P.operations d, a.val = f}
  funAllowed := by
    rintro f ⟨d,_,a,_,rfl⟩
    exact a.property

def family : CoverFamily ops obs where
  ofSample := P.candidates
  mono := by
    intro D E hDE
    constructor
    · rintro i x ⟨d,hd,a,ha,he⟩
      exact ⟨d,hDE hd,a,ha,he⟩
    · rintro i c ⟨d,hd,a,ha,he⟩
      exact ⟨d,hDE hd,a,ha,he⟩
    · rintro f ⟨d,hd,a,ha,he⟩
      exact ⟨d,hDE hd,a,ha,he⟩

/-- Proof obligations involve one observed result, not arbitrary finite
    sets or the behavior of a reconstructed hypothesis. -/
structure CompleteAt : Prop where
  decompositions : ∀ {i} (c : O i → O obs) (x : O i)
    (hc : LinearContext ops i obs c) (hx : Generated ops i x),
    (⟨x,hx⟩ ∈ P.values (c x) i) ∧ (⟨c,hc⟩ ∈ P.contexts (c x) i)
  rule : ∀ (f : TypedOp O B h) (hf : f ∈ ops) (c : O f.out → O obs)
    (_hc : LinearContext ops f.out obs c) (xs : (j : Fin f.arity) → O (f.arg j)),
    (∀ j, Generated ops _ (xs j)) → ⟨f,hf⟩ ∈ P.operations (c (f.eval xs))

theorem complete (H : P.CompleteAt) : P.family.Complete := by
  constructor
  · intro D i c x hc hx hd
    exact ⟨⟨c x,hd,⟨x,hx⟩,(H.decompositions c x hc hx).1,rfl⟩,
      ⟨c x,hd,⟨c,hc⟩,(H.decompositions c x hc hx).2,rfl⟩⟩
  · intro D f c xs hf hc hs hd
    exact ⟨_,hd,⟨f,hf⟩,H.rule f hf c hc xs hs,rfl⟩

section Executable
variable [∀ i, DecidableEq (O i)]
variable (leObs : O obs → O obs → Prop) [DecidableRel leObs]
variable [IsTrans (O obs) leObs] [IsAntisymm (O obs) leObs] [IsTotal (O obs) leObs]

def valueList (D : Finset (O obs)) (i : S) :
    List ((P.candidates D).Available i) :=
  (D.sort leObs).attach.flatMap fun d => (P.values d.val i).attach.map fun a =>
    ⟨a.val.val,⟨d.val,(Finset.mem_sort leObs).mp d.property,a.val,a.property,rfl⟩⟩

def contextList (D : Finset (O obs)) (i : S) :
    List {c : O i → O obs // c ∈ (P.candidates D).con i} :=
  (D.sort leObs).attach.flatMap fun d => (P.contexts d.val i).attach.map fun a =>
    ⟨a.val.val,⟨d.val,(Finset.mem_sort leObs).mp d.property,a.val,a.property,rfl⟩⟩

def operationList (D : Finset (O obs)) :
    List {f : TypedOp O B h // f ∈ (P.candidates D).funs} :=
  (D.sort leObs).attach.flatMap fun d => (P.operations d.val).attach.map fun a =>
    ⟨a.val.val,⟨d.val,(Finset.mem_sort leObs).mp d.property,a.val,a.property,rfl⟩⟩

/-- No equality test on functions or on operations: retain duplicates and
    enumerate the union by concatenation. Only value membership needs equality. -/
def enumeration (sorts : List S) (hs : ∀ i, i ∈ sorts) (D : Finset (O obs)) :
    (P.family.ofSample D).Enumeration where
  sorts := sorts
  allSorts := hs
  available := P.valueList leObs D
  allAvailable := by
    rintro i ⟨_,d,hd,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨⟨d,(Finset.mem_sort leObs).mpr hd⟩,List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩⟩
  operations := P.operationList leObs D
  allOperations := by
    rintro ⟨_,d,hd,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨⟨d,(Finset.mem_sort leObs).mpr hd⟩,List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩⟩
  contexts := P.contextList leObs D
  allContexts := by
    rintro i ⟨_,d,hd,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨⟨d,(Finset.mem_sort leObs).mpr hd⟩,List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩⟩
  subDecision i x :=
    decidable_of_iff (x ∈ (P.valueList leObs D i).map Subtype.val) (by
      constructor
      · intro hx
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        exact a.property
      · rintro ⟨d,hd,a,ha,rfl⟩
        let v : (P.candidates D).Available i := ⟨a.val,⟨d,hd,a,ha,rfl⟩⟩
        exact List.mem_map.mpr ⟨v, List.mem_flatMap.mpr
          ⟨⟨d,(Finset.mem_sort leObs).mpr hd⟩,List.mem_attach _ _,
          List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,rfl⟩⟩,rfl⟩)

end Executable

section Learner
variable [DecidableEq S] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (B i)]
variable (leObs : O obs → O obs → Prop) [DecidableRel leObs]
variable [IsTrans (O obs) leObs] [IsAntisymm (O obs) leObs] [IsTotal (O obs) leObs]

def executable (sorts : List S) (hs : ∀ i, i ∈ sorts)
    (query : (D : Finset (O obs)) → (x : O obs) → (P.family.Reconstruction D).DownwardCover x) :
    P.family.ExecutableCovers where
  sample := P.enumeration leObs sorts hs
  query := query

end Learner
end LocalLists
end CoverFamily
end P11
