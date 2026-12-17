import P11.TreePrune

namespace P11.GroundTrees

mutual
  /- Direct finite recursive cover. It is used to validate closure, not as a
      candidate-count or running-time claim: it generates all cuts before
      filtering by rank. -/
  def pruneChoices (k : Nat) : Tree → List Tree
    | .node f ts =>
      (List.range k).map parameter ++ (pruneForestChoices k ts).map (.node f)
  def pruneForestChoices (k : Nat) : List Tree → List (List Tree)
    | [] => [[]]
    | t::ts => (pruneChoices k t).flatMap fun x =>
        (pruneForestChoices k ts).map (List.cons x)
end

mutual
  theorem mem_prune_sound (k : Nat) :
      ∀ (t s : Tree), s ∈ pruneChoices k t → Prunes k s t
    | .node f ts,s,h => by
      simp only [pruneChoices,List.mem_append,List.mem_map,List.mem_range] at h
      rcases h with ⟨i,hi,rfl⟩ | ⟨us,hu,rfl⟩
      · exact .hole i hi _
      · exact .keep f (mem_pruneForest_sound k ts us hu)
  theorem mem_pruneForest_sound (k : Nat) :
      ∀ (ts us : List Tree), us ∈ pruneForestChoices k ts → PrunesForest k us ts
    | [],us,h => by
      have e : us = [] := List.mem_singleton.mp h
      subst us
      exact .nil
    | t::ts,us,h => by
      simp only [pruneForestChoices,List.mem_flatMap,List.mem_map] at h
      obtain ⟨x,hx,xs,hs,rfl⟩ := h
      exact .cons (mem_prune_sound k t x hx) (mem_pruneForest_sound k ts xs hs)
end

mutual
  theorem mem_prune_complete {k : Nat} {s t : Tree} (h : Prunes k s t) :
      s ∈ pruneChoices k t := by
    cases h with
    | hole i hi t =>
      cases t with
      | node f ts => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    | keep f hf =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem_pruneForest_complete hf,rfl⟩)
  theorem mem_pruneForest_complete {k : Nat} {ss ts : List Tree} (h : PrunesForest k ss ts) :
      ss ∈ pruneForestChoices k ts := by
    cases h with
    | nil => exact List.mem_cons_self
    | cons h hf =>
      exact List.mem_flatMap.mpr ⟨_,mem_prune_complete h,
        List.mem_map.mpr ⟨_,mem_pruneForest_complete hf,rfl⟩⟩
end

def fragmentChoices (k : Nat) (t : Tree) : List Tree :=
  (subtrees t).flatMap (pruneChoices k)

theorem fragmentChoices_exact (k : Nat) (t s : Tree) :
    s ∈ fragmentChoices k t ↔ Fragment k s t := by
  simp only [fragmentChoices,List.mem_flatMap,mem_subtrees]
  exact ⟨fun ⟨u,hu,h⟩ => ⟨u,hu,mem_prune_sound k _ _ h⟩,
    fun ⟨u,hu,h⟩ => ⟨u,hu,mem_prune_complete h⟩⟩

namespace MarkerDecoder

def rankedFragmentChoices (k j : Nat) (t : Tree) : List (RankValue j) :=
  (fragmentChoices k t).filterMap fun s => if hj : hasRank j s = true then some ⟨s,hj⟩ else none

theorem rankedFragmentChoices_exact (k j : Nat) (t : Tree) (s : RankValue j) :
    s ∈ rankedFragmentChoices k j t ↔ Fragment k s.val t := by
  rw [← fragmentChoices_exact]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp h
    by_cases hj : hasRank j x = true
    · have e : (⟨x,hj⟩ : RankValue j) = s := by simpa [hj] using he
      exact (congrArg Subtype.val e) ▸ hx
    · simp [hj] at he
  · intro h
    exact List.mem_filterMap.mpr ⟨s.val,h,by simp [s.property]⟩

end MarkerDecoder
end P11.GroundTrees
