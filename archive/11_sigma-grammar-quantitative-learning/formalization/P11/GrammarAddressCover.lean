import P11.PruneAddressComplete

namespace P11.GroundTrees.MarkerDecoder

def rankedAddressChoices (k j : Nat) (t : Tree) : List (RankValue j) :=
  (contextCoverOfRank t k j).filterMap fun s => if hs : hasRank j s = true then some ⟨s,hs⟩ else none

theorem rankedAddressChoices_exact {k j : Nat} (hj : j ≤ k) (t : Tree) (s : RankValue j) :
    s ∈ rankedAddressChoices k j t ↔ Fragment k s.val t := by
  rw [← rankedAddress_exact hj s.property]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp h
    by_cases hv : hasRank j x = true
    · have e : (⟨x,hv⟩ : RankValue j) = s := by simpa [hv] using he
      exact (congrArg Subtype.val e) ▸ hx
    · simp [hv] at he
  · intro h
    exact List.mem_filterMap.mpr ⟨s.val,h,by simp [s.property]⟩

theorem rankedAddressChoices_count (k j : Nat) (t : Tree) :
    (rankedAddressChoices k j t).length ≤ nodeCount t * (nodeCount t * k + 1)^k :=
  (List.length_filterMap_le _ _).trans (rankCover_bound t k j)

universe u v
variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}
variable {N : Fin (k+1) → Type v} {obs : Fin (k+1)}
variable {G : Grammar h N obs} {ranks : Nat → Option Nat}

namespace GrammarSources

variable (gs : GrammarSources G ranks)

/-- A concrete downward chart cover using the bounded address search,
    rather than the auxiliary unbounded recursive pruning enumerator. -/
def addressCover (x : RankValue obs.val) : G.DownwardCover x where
  values := fun i => rankedAddressChoices k i.val x.val
  root := (rankedAddressChoices_exact (by omega : obs.val ≤ k) _ _).mpr
    (Fragment.of_subtree (.refl _))
  child := by
    intro a ha j
    have h₁ := (a.rule.op.arg j).isLt
    have h₂ := a.rule.op.out.isLt
    apply (rankedAddressChoices_exact (by omega : (a.rule.op.arg j).val ≤ k) _ _).mpr
    exact (RankedOp.input_fragment ranks (gs.presentation a.rule a.allowed) a.args
      (gs.ready a) (gs.profile a) (gs.output a) j).trans
      ((rankedAddressChoices_exact (by omega : a.rule.op.out.val ≤ k) _ _).mp ha)

theorem address_cover_count (x : RankValue obs.val) (i : Fin (k+1)) :
    ((gs.addressCover x).values i).length ≤
      nodeCount x.val * (nodeCount x.val * k + 1)^k :=
  rankedAddressChoices_count k i.val x.val

theorem compile_address_grammar [DecidableEq (Grammar.Cell N (fun i => RankValue i.val))]
    (P : G.FinitePresentation) (x : RankValue obs.val) :
    (P.compile (gs.addressCover x)).run = true ↔ x ∈ G.lang :=
  P.compile_correct (gs.addressCover x)

end GrammarSources
end P11.GroundTrees.MarkerDecoder
