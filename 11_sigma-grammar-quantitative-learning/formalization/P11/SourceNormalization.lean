import P11.SourceCompiler

namespace P11.GroundTrees.MarkerDecoder

theorem lookup_perm {A : Type} {xs ys : List (Nat × A)}
    (hp : xs.Perm ys) (hn : (xs.map Prod.fst).Nodup) (i : Nat) :
    lookup xs Prod.fst i = lookup ys Prod.fst i := by
  have hm := (hp.map Prod.fst).nodup_iff.mp hn
  cases hx : lookup xs Prod.fst i with
  | some a =>
    obtain ⟨ha,he⟩ := lookup_mem_key xs i a hx
    exact (he ▸ lookup_exact hm (hp.mem_iff.mp ha)).symm
  | none =>
    cases hy : lookup ys Prod.fst i with
    | none => rfl
    | some a =>
      obtain ⟨ha,he⟩ := lookup_mem_key ys i a hy
      have hh : lookup xs Prod.fst i = some a := he ▸ lookup_exact hn (hp.mem_iff.mpr ha)
      rw [hx] at hh
      contradiction

/-- Only the numeric parameter order of a call is canonical; order of
    terminal children is unchanged. This operation is used on contiguous,
    uniquely keyed argument lists from the checked source syntax. -/
def orderArgs (xs : List (Nat × Outer)) : List (Nat × Outer) :=
  (List.range xs.length).filterMap (lookup xs Prod.fst)

theorem orderArgs_perm {xs ys : List (Nat × Outer)} (hp : xs.Perm ys)
    (hn : (xs.map Prod.fst).Nodup) : orderArgs xs = orderArgs ys := by
  unfold orderArgs
  rw [hp.length_eq]
  congr 1
  funext i
  exact lookup_perm hp hn i

mutual
  def normalOuter : Outer → Outer
    | .param j => .param j
    | .term f ts => .term f (normalForest ts)
    | .call i as => .call i (orderArgs (normalArgs as))
  def normalForest : List Outer → List Outer
    | [] => []
    | t::ts => normalOuter t :: normalForest ts
  def normalArgs : List (Nat × Outer) → List (Nat × Outer)
    | [] => []
    | (j,t)::ts => (j,normalOuter t)::normalArgs ts
end

theorem normalArgs_map (os : List (Nat × Outer)) :
    normalArgs os = os.map fun jt => (jt.1,normalOuter jt.2) := by
  induction os with
  | nil => rfl
  | cons x xs ih => obtain ⟨j,t⟩ := x; simp [normalArgs,ih]

mutual
  theorem inline_normal (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ (o : Outer) (t : Template), SourceReady ranks env o → inlineOuter env o = some t →
        normalOuter (detach t) = normalOuter o
    | .param j, t, _, h => by
      have he : Template.param j = t := Option.some.inj h
      subst t
      rfl
    | .term f os,t,hr,h => by
      cases ho : inlineForest env os with
      | none => simp [inlineOuter,ho] at h
      | some ts =>
        have he : Template.term f ts = t := by simpa [inlineOuter,ho] using h
        subst t
        simp [detach,normalOuter,inlineForest_normal ranks env os ts hr.2 ho]
    | .call i os,t,hr,h => by
      obtain ⟨hp,hready,s,hs,hrank,_⟩ := hr
      cases ha : inlineArgs env os with
      | none => simp [inlineOuter,hs,ha] at h
      | some as =>
        cases hb : readBody as s with
        | none => simp [inlineOuter,hs,ha,hb] at h
        | some b =>
          have he : Template.call i b = t := by simpa [inlineOuter,hs,ha,hb] using h
          subst t
          obtain ⟨hn,hkey⟩ := inlineArgs_normal ranks env os as hready ha
          have hp' : (as.map Prod.fst).Perm (List.range os.length) := hkey.symm ▸ hp
          have hperm := (readBody_bijective hrank hp' hb).map
            (fun (jt : Nat × Template) => (jt.1,normalOuter (detach jt.2)))
          have hperm' : (normalArgs (detachArgs b)).Perm (normalArgs os) := by
            rw [detachArgs_eq,normalArgs_map ((arguments b).map _),List.map_map]
            exact hn ▸ hperm
          have hn' : ((normalArgs os).map Prod.fst).Nodup := by
            simpa [normalArgs_map,List.map_map,Function.comp_def] using hp.nodup_iff.mpr List.nodup_range
          simp only [normalOuter,detach]
          rw [orderArgs_perm hperm' ((hperm'.map Prod.fst).nodup_iff.mpr hn')]
  theorem inlineForest_normal (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ (os : List Outer) (ts : List Template),
        SourceForestReady ranks env os → inlineForest env os = some ts →
        normalForest (detachForest ts) = normalForest os
    | [],ts,_,h => by
      have he : [] = ts := Option.some.inj h
      subst ts
      rfl
    | o::os,ts,hr,h => by
      cases ha : inlineOuter env o with
      | none => simp [inlineForest,ha] at h
      | some t =>
        cases hb : inlineForest env os with
        | none => simp [inlineForest,ha,hb] at h
        | some us =>
          have he : t::us = ts := by simpa [inlineForest,ha,hb] using h
          subst ts
          simp [detachForest,normalForest,inline_normal ranks env o t hr.1 ha,
            inlineForest_normal ranks env os us hr.2 hb]
  theorem inlineArgs_normal (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ (os : List (Nat × Outer)) (as : BoundArgs), SourceArgsReady ranks env os →
        inlineArgs env os = some as →
        as.map (fun jt => (jt.1,normalOuter (detach jt.2))) = normalArgs os ∧
          os.map Prod.fst = as.map Prod.fst
    | [],as,_,h => by
      have he : [] = as := Option.some.inj h
      subst as
      exact ⟨rfl,rfl⟩
    | (i,o)::os,as,hr,h => by
      cases ha : inlineOuter env o with
      | none => simp [inlineArgs,ha] at h
      | some t =>
        cases hb : inlineArgs env os with
        | none => simp [inlineArgs,ha,hb] at h
        | some us =>
          have he : (i,t)::us = as := by simpa [inlineArgs,ha,hb] using h
          subst as
          obtain ⟨h₁,h₂⟩ := inlineArgs_normal ranks env os us hr.2 hb
          exact ⟨by simp [normalArgs,inline_normal ranks env o t hr.1 ha,h₁],
            by simp [h₂]⟩
end

end P11.GroundTrees.MarkerDecoder
