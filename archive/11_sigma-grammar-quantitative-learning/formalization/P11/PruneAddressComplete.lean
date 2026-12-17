import P11.PruneAddressReplay

namespace P11.GroundTrees

mutual
  theorem resultMarks_labels : ∀ (s : Tree) (js : List Nat), holeLabels s = some js →
      (resultMarks s).map Prod.snd = js
    | .node f ts,js,h => by
      by_cases hf : f % 2 = 0
      · exact (by simpa [resultMarks,hf] using
          resultForestMarks_labels ts 0 js (by simpa [holeLabels,hf] using h))
      · cases ts with
        | nil => simpa [resultMarks,holeLabels,hf] using h
        | cons t ts => simp [holeLabels,hf] at h
  theorem resultForestMarks_labels : ∀ (ss : List Tree) (i : Nat) (js : List Nat),
      forestLabels ss = some js → (resultForestMarks ss i).map Prod.snd = js
    | [],_,js,h => (Option.some.inj h)
    | s::ss,i,js,h => by
      cases hs : holeLabels s with
      | none => simp [forestLabels,hs] at h
      | some as =>
        cases hss : forestLabels ss with
        | none => simp [forestLabels,hs,hss] at h
        | some bs =>
          have e : as++bs=js := by simpa [forestLabels,hs,hss] using h
          subst js
          simp [resultForestMarks,prependMark,List.map_map,Function.comp_def,
            resultMarks_labels s as hs,resultForestMarks_labels ss (i+1) bs hss]
end

private theorem forest_mark_first {ss : List Tree} {i : Nat} {m : CutMark}
    (h : m ∈ resultForestMarks ss i) : ∃ j p, i ≤ j ∧ m.1 = j::p := by
  induction ss generalizing i with
  | nil => simp [resultForestMarks] at h
  | cons s ss ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact ⟨i,a.1,le_refl _,rfl⟩
    · obtain ⟨j,p,hj,hp⟩ := ih h
      exact ⟨j,p,by omega,hp⟩

private def Apart (x y : CutMark) : Prop := ¬ x.1 <+: y.1 ∧ ¬ y.1 <+: x.1

mutual
  theorem resultMarks_apart : ∀ s : Tree, (resultMarks s).Pairwise Apart
    | .node f ts => by
      by_cases hf : f % 2 = 0
      · simpa [resultMarks,hf] using resultForestMarks_apart ts 0
      · simp [resultMarks,hf]
  theorem resultForestMarks_apart : ∀ (ss : List Tree) (i : Nat),
      (resultForestMarks ss i).Pairwise Apart
    | [],_ => by simp [resultForestMarks]
    | s::ss,i => by
      simp only [resultForestMarks,List.pairwise_append,List.pairwise_map]
      refine ⟨(resultMarks_apart s).imp ?_, resultForestMarks_apart ss (i+1),?_⟩
      · intro a b h
        simpa [Apart,prependMark,List.cons_prefix_cons] using h
      · intro a ha b hb
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨j,p,hj,hp⟩ := forest_mark_first hb
        have he : i ≠ j := by omega
        simp [Apart,prependMark,hp,List.cons_prefix_cons,he,Ne.symm he]
end

mutual
  theorem resultMarks_address {k : Nat} {s t : Tree} (h : Prunes k s t)
      {m : CutMark} (hm : m ∈ resultMarks s) : ∃ u, atAddress t m.1 = some u := by
    cases h with
    | hole i hi t =>
      have he : m = ([],(2*i+1)/2) := by simpa [resultMarks,parameter] using hm
      exact ⟨t,by simp [he,atAddress]⟩
    | keep f hf =>
      rename_i xs ys
      by_cases h : f % 2 = 0
      · rcases resultForestMarks_address hf 0 (by simpa [resultMarks,h] using hm) with
          ⟨j,p,u,x,_,hm',hg,ha⟩
        simp only [Nat.sub_zero] at hg
        exact ⟨u,by simpa [hm',atAddress,hg] using ha⟩
      · have he : m = ([],f/2) := by simpa [resultMarks,h] using hm
        exact ⟨Tree.node f ys,by simp [he,atAddress]⟩
  theorem resultForestMarks_address {k : Nat} {ss ts : List Tree} (h : PrunesForest k ss ts)
      (i : Nat) {m : CutMark} (hm : m ∈ resultForestMarks ss i) :
      ∃ j p u x, i ≤ j ∧ m.1 = j::p ∧ ts[j-i]? = some x ∧ atAddress x p = some u := by
    cases h with
    | nil => simp [resultForestMarks] at hm
    | cons ha hb =>
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hm
        obtain ⟨u,hu⟩ := resultMarks_address ha ha'
        exact ⟨i,a.1,u,_,le_refl _,rfl,by simp,hu⟩
      · obtain ⟨j,p,u,x,hj,hm',hg,hu⟩ := resultForestMarks_address hb (i+1) hm
        refine ⟨j,p,u,x,by omega,hm',?_ ,hu⟩
        rw [show j-i=(j-(i+1))+1 by omega]
        simpa using hg
end

theorem subtree_selected {s t : Tree} (h : Subtree s t) :
    ∃ p, atAddress t p = some s := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | descend hm hs ih =>
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨p,hp⟩ := ih
    exact ⟨j::p,by simp [atAddress,hj,hp]⟩

theorem prunes_in_contextCuts {k j : Nat} {s t : Tree}
    (h : Prunes k s t) (hj : j ≤ k) (hr : hasRank j s = true) : s ∈ contextCuts t k := by
  obtain ⟨js,hs,hp⟩ := (hasRank_spec _ _).mp hr
  have hm := resultMarks_labels s js hs
  apply (mem_contextCuts _ _ _).mpr
  refine ⟨resultMarks s,?_,?_,replay_prunes h hs⟩
  · have hkeys : ((resultMarks s).map Prod.snd).Nodup :=
      hm.symm ▸ hp.nodup_iff.mpr List.nodup_range
    exact ((resultMarks_apart s).and (List.pairwise_map.mp hkeys)).imp
      (fun h => ⟨h.1.1,h.1.2,h.2⟩)
  · apply (mem_markLists _ _ _).mpr
    constructor
    · have hlen := congrArg List.length hm
      simpa only [List.length_map,hp.length_eq,List.length_range] using
        (show (resultMarks s).length ≤ k from by simpa using
          (show ((resultMarks s).map Prod.snd).length ≤ k from
            hlen.trans (hp.length_eq.trans List.length_range) ▸ hj))
    · intro m hm'
      obtain ⟨v,hv⟩ := resultMarks_address h hm'
      have hlabel : m.2 ∈ js := hm ▸ List.mem_map_of_mem hm'
      have hjm : m.2 < j := List.mem_range.mp (hp.mem_iff.mp hlabel)
      exact List.mem_flatMap.mpr ⟨m.1,(positions_spec _ _).mpr ⟨v,hv⟩,
        List.mem_map.mpr ⟨m.2,List.mem_range.mpr (lt_of_lt_of_le hjm hj),by cases m; rfl⟩⟩

namespace MarkerDecoder

theorem rankedAddress_exact {k j : Nat} {t s : Tree} (hj : j ≤ k)
    (hr : hasRank j s = true) : s ∈ contextCoverOfRank t k j ↔ Fragment k s t := by
  constructor
  · intro h
    exact contextCover_fragment ((mem_rankCover t s k j).mp h).1
  · rintro ⟨u,hu,h⟩
    obtain ⟨p,hp⟩ := subtree_selected hu
    exact List.mem_filter.mpr ⟨(mem_contextCover t s k).mpr
      ⟨p,u,hp,prunes_in_contextCuts h hj hr⟩,hr⟩

end MarkerDecoder
end P11.GroundTrees
