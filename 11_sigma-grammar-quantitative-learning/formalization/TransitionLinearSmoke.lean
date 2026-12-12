import P11.TransitionLinearDecision

namespace P11.FixedTyping.LabelledGraph.LinearSmoke

private def d (p : Bool) (a : Fin 3) : Bool := if a=2 then false else p
private def d' (p : Bool) (a : Fin 2) : Bool := if a=1 then false else p

-- Taking only the multiplicity of different targets would miss this:
-- the two literal neutral letters are parallel edges of the pair graph.
example : (scanLabels d id Finset.univ (pairRoots [false,true]) [0,1,2]).value = true :=
  by native_decide

example : (scanLabels d' id Finset.univ (pairRoots [false,true]) [0,1]).value = false :=
  by native_decide

-- An edge can be internal without making its source pair mergeable.
example : (scanLabels d id ∅ (pairRoots [false,true]) [0,1,2]).value = false :=
  by native_decide

private theorem failing (K : MinimalIdeal (Generated d)) :
    ¬ FibreCondition K (Generated.typing d) := by
  apply (Generated.failure_iff_branch d K).mpr
  exact ⟨(false,true),⟨by decide,false,[2],rfl⟩,0,1,by decide,⟨[],rfl⟩,⟨[],rfl⟩⟩

example (K : MinimalIdeal (Generated d)) :
    ∃ k, LinearRun d [false,true] [0,1,2] true k ∧ k ≤ 4800 := by
  have hL (a : Fin 3) : a ∈ ([0,1,2] : List (Fin 3)) := by
    obtain ⟨a,ha⟩ := a
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl <;> simp [Fin.ext_iff]
  have ht (q : Bool) : q ∈ [false,true] := by cases q <;> simp
  obtain ⟨b,k,hr,hb,hk⟩ :=
    linear_transition_test d [false,true] [0,1,2] (by decide) (by decide) ht hL
      (by decide) (by decide) K
  have he := hb.mpr (failing K)
  subst b
  exact ⟨k,hr,hk⟩

end P11.FixedTyping.LabelledGraph.LinearSmoke
