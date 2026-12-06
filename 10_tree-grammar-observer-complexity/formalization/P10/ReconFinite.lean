import P10.Recon
import P10.Filter
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Set.Finite.Lattice

namespace P10.Reconstruction

def subtreeList {S : Signature.{0}} : Term S → List (Term S)
  | .node f cs => .node f cs :: (List.ofFn fun i => subtreeList (cs i)).flatten

theorem mem_subtreeList_self {S : Signature.{0}} (t : Term S) : t ∈ subtreeList t := by
  cases t; simp [subtreeList]

theorem mem_subtreeList_fill {S : Signature.{0}} (c : Context S) (t : Term S) :
    t ∈ subtreeList (c.fill t) := by
  induction c with
  | hole => exact mem_subtreeList_self t
  | step f j side c ih =>
    apply List.mem_cons_of_mem
    apply List.mem_flatten.mpr
    refine ⟨subtreeList (c.fill t),List.mem_ofFn.mpr ⟨j,?_⟩,ih⟩
    simp

theorem support_finite {S : Signature.{0}} {D : Set (Term S)} (h : D.Finite) :
    Set.Finite {t | Supported D t} := by
  classical
  apply (h.biUnion (t := fun u => ((subtreeList u).toFinset : Set (Term S)))
    (fun u _ => (subtreeList u).toFinset.finite_toSet)).subset
  rintro t ⟨c,hc⟩
  exact Set.mem_iUnion₂.mpr ⟨c.fill t,hc,List.mem_toFinset.mpr (mem_subtreeList_fill c t)⟩

theorem state_finite {S : Signature.{0}} (a : Algebra S A) {D : Set (Term S)}
    (h : D.Finite) : Finite (State a D) := by
  letI : Finite (Subterms D) := (support_finite h).to_subtype
  exact Finite.of_surjective (cls a) (@Quotient.mk_surjective _ (stateSetoid a D))

theorem output_regular {S : Signature.{0}} (a : Algebra S A) {D : Set (Term S)}
    (h : D.Finite) : Regular (output a D) := by
  letI := state_finite a h
  exact ⟨State a D,Fintype.ofFinite _,grammar a D,rfl⟩

end P10.Reconstruction
