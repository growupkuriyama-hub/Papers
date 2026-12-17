import P11.CountingWorkTapeMachine
import P11.TwoTrackGraphLookup

/-! The encoded adjacency-table graph matches the existing indexed
census interface. A miss becomes a self-loop, which cannot create
a new reachable vertex. This does not yet compile the census. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Relation

def graphDelta {N : ℕ} (A : Fin N → Fin N → Bool) (p a : Fin N) : Fin N :=
  if A p a then a else p

def graphArc {N : ℕ} (A : Fin N → Fin N → Bool) (p q : Fin N) : Bool :=
  (p==q) || A p q

theorem graphArc_iff {N : ℕ} (A : Fin N → Fin N → Bool) (p q : Fin N) :
    graphArc A p q=true ↔ HasArc (graphDelta A) p q := by
  simp only [graphArc,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro (rfl | h)
    · refine ⟨p,?_⟩
      simp [graphDelta]
    · exact ⟨q,by simp [graphDelta,h]⟩
  · rintro ⟨a,h⟩
    by_cases he : A p a=true
    · right
      have heq : a=q := by simpa [graphDelta,he] using h
      simpa only [heq] using he
    · left
      simpa [graphDelta,he] using h

theorem graphDelta_reach_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    Reach (graphDelta A) s t ↔ ReflTransGen (fun p q => A p q=true) s t := by
  constructor
  · rintro ⟨l,h⟩
    induction l generalizing s with
    | nil =>
      have he : s=t := h
      subst t
      exact .refl
    | cons a l ih =>
      rw [read_cons] at h
      by_cases e : A s a=true
      · have hr : read (graphDelta A) a l=t := by simpa [graphDelta,e] using h
        exact ReflTransGen.head e (ih a hr)
      · exact ih s (by simpa [graphDelta,e] using h)
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | @tail p q _ he ih =>
      exact ih.trans ⟨[q],by simp [graphDelta,he,read_nil]⟩

/-- The indexed counting machine used elsewhere in the formalization
can use the explicit graph matrix without a semantic mismatch.
Lookup of the off-diagonal part is supplied by the physical graph
query; the full counting controller still requires code generation. -/
theorem encoded_graph_counting_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    P11.Complexity.IndexedMachine.Run
      (Stream.Machine.nonreachCode (graphDelta A) (Stream.Machine.ordinalVertex s) s t
        N (N-1) (graphArc A)) (.inl (.inl (N-1,0,1))) () ↔
      ¬ ReflTransGen (fun p q => A p q=true) s t :=
  (Stream.Machine.ordinal_run_iff_reach (graphDelta A) s t (graphArc A) (graphArc_iff A)).trans
    (not_congr (graphDelta_reach_iff A s t))

end P11.Complexity.WorkTape.TwoTrack.Wide
