import P11.FreezeOperands

namespace P11.GroundTrees.MarkerDecoder

mutual
  theorem paste_counts (args : List (Nat × Outer)) :
      ∀ t js o, holeLabels t = some js → pasteOuter args t = some o →
        sourceInfo o = sourceArgsInfo (js.filterMap (lookup args Prod.fst))
    | .node f ts,js,o,hj,ho => by
      by_cases hf : f % 2 = 0
      · have hh : forestLabels ts = some js := by simpa [holeLabels,hf] using hj
        cases h : pasteOuterForest args ts with
        | none => simp [pasteOuter,hf,h] at ho
        | some os =>
          have e : Outer.term (f/2) os = o := by simpa [pasteOuter,hf,h] using ho
          subst o
          exact pasteForest_counts args ts js os hh h
      · cases ts with
        | nil =>
          have hjs : [f/2] = js := by simpa [holeLabels,hf] using hj
          subst js
          cases h : lookup args Prod.fst (f/2) with
          | none => simp [pasteOuter,hf,h] at ho
          | some jo =>
            have he : jo.2 = o := by simpa [pasteOuter,hf,h] using ho
            subst o
            cases ho : sourceInfo jo.2
            simp [h,sourceArgsInfo,joinInfo,emptyInfo,ho]
        | cons t ts => simp [holeLabels,hf] at hj
  theorem pasteForest_counts (args : List (Nat × Outer)) :
      ∀ ts js os, forestLabels ts = some js → pasteOuterForest args ts = some os →
        sourceForestInfo os = sourceArgsInfo (js.filterMap (lookup args Prod.fst))
    | [],js,os,hj,ho => by cases hj; cases ho; rfl
    | t::ts,js,os,hj,ho => by
      cases ha : holeLabels t with
      | none => simp [forestLabels,ha] at hj
      | some is =>
        cases hb : forestLabels ts with
        | none => simp [forestLabels,ha,hb] at hj
        | some ks =>
          have hj' : is++ks = js := by simpa [forestLabels,ha,hb] using hj
          subst js
          cases hx : pasteOuter args t with
          | none => simp [pasteOuterForest,hx] at ho
          | some o =>
            cases hy : pasteOuterForest args ts with
            | none => simp [pasteOuterForest,hx,hy] at ho
            | some ss =>
              have hh : o::ss = os := by simpa [pasteOuterForest,hx,hy] using ho
              subst os
              rw [sourceForestInfo,paste_counts args t is o ha hx,pasteForest_counts args ts ks ss hb hy]
              rw [List.filterMap_append]
              generalize is.filterMap (lookup args Prod.fst) = ls
              generalize ks.filterMap (lookup args Prod.fst) = rs
              induction ls with
              | nil =>
                cases h : sourceArgsInfo rs
                simp [sourceArgsInfo,joinInfo,emptyInfo,h]
              | cons a ls ih =>
                rcases a with ⟨i,a⟩
                simp [sourceArgsInfo,← ih,joinInfo,List.append_assoc,Bool.and_assoc]
end

private theorem filter_keys (args ls : List (Nat × Outer))
    (H : ∀ v ∈ ls, lookup args Prod.fst v.1 = some v) :
    (ls.map Prod.fst).filterMap (lookup args Prod.fst) = ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp [H a List.mem_cons_self,ih (fun v hv => H v (List.mem_cons_of_mem _ hv))]

private theorem argsInfo_perm {as bs : List (Nat × Outer)} (p : as.Perm bs) :
    (sourceArgsInfo as).calls.Perm (sourceArgsInfo bs).calls ∧
      (sourceArgsInfo as).params.Perm (sourceArgsInfo bs).params := by
  induction p with
  | nil => exact ⟨List.Perm.refl _,List.Perm.refl _⟩
  | cons a h ih =>
    obtain ⟨i,a⟩ := a
    exact ⟨List.Perm.append_left _ ih.1,List.Perm.append_left _ ih.2⟩
  | swap a b as =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    exact ⟨by simp [sourceArgsInfo,joinInfo,← List.append_assoc]; exact
          List.Perm.append_right _ List.perm_append_comm,
      by simp [sourceArgsInfo,joinInfo,← List.append_assoc]; exact
          List.Perm.append_right _ List.perm_append_comm⟩
  | trans p q hp hq => exact ⟨hp.1.trans hq.1,hp.2.trans hq.2⟩

/-- Pasting a linear nondeleting operand preserves all unresolved calls
    and external parameters of the supplied args, even if the operand
    visits its own parameter labels in a different order. -/
theorem paste_preserves_profile {t : Tree} {args : List (Nat × Outer)} {o : Outer}
    (hr : hasRank args.length t = true)
    (ha : (args.map Prod.fst).Perm (List.range args.length))
    (hp : pasteOuter args t = some o) :
    (sourceInfo o).calls.Perm (sourceArgsInfo args).calls ∧
      (sourceInfo o).params.Perm (sourceArgsInfo args).params := by
  obtain ⟨js,hj,hper⟩ := (hasRank_spec _ _).mp hr
  have hn : (args.map Prod.fst).Nodup := ha.nodup_iff.mpr (List.nodup_range)
  have hk := filter_keys args args (fun v hv => lookup_exact hn hv)
  have hargs := (hper.trans ha.symm).filterMap (lookup args Prod.fst)
  rw [hk] at hargs
  rw [paste_counts args t js o hj hp]
  exact argsInfo_perm hargs

end P11.GroundTrees.MarkerDecoder
