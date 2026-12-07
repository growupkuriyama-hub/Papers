import P11.RankedRuleSearch

namespace P11.GroundTrees.MarkerDecoder

abbrev BoundArgs := List (Nat × Template)

private theorem lookup_key {X : Type} (xs : List X) (key : X → Nat) (i : Nat) (a : X)
    (h : lookup xs key i = some a) : key a = i := by
  induction xs with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    by_cases he : key x = i
    · have e : x = a := by simpa [lookup,he] using h
      exact e ▸ he
    · exact ih (by simpa [lookup,he] using h)

mutual
  /-- Build an operand body from the independently supplied operand tree.
      Parameters select external arguments by label, not by traversal order. -/
  def readBody (args : BoundArgs) : Tree → Option Body
    | .node f ts =>
      if f % 2 = 0 then (readBodyForest args ts).map (.term (f/2))
      else if ts.isEmpty then
        (lookup args Prod.fst (f/2)).map (fun jt => .slot jt.1 jt.2)
      else none
  def readBodyForest (args : BoundArgs) : List Tree → Option (List Body)
    | [] => some []
    | s::ss => do
      let a ← readBody args s
      let b ← readBodyForest args ss
      return a::b
end

mutual
  theorem readBody_sound (args : BoundArgs) :
      ∀ (s : Tree) (b : Body), readBody args s = some b →
        skeleton b = s ∧ ∃ js, holeLabels s = some js ∧
          arguments b = js.filterMap (lookup args Prod.fst)
    | .node f ts, b, h => by
      by_cases hf : f % 2 = 0
      · cases ht : readBodyForest args ts with
        | none => simp [readBody,hf,ht] at h
        | some bs =>
          have he : Body.term (f/2) bs = b := by simpa [readBody,hf,ht] using h
          subst b
          obtain ⟨he,js,hl,ha⟩ := readBodyForest_sound args ts bs ht
          have hn : 2*(f/2)=f := by omega
          exact ⟨by simp [skeleton,he,hn],js,by simp [holeLabels,hf,hl],ha⟩
      · cases ts with
        | cons t ts => simp [readBody,hf] at h
        | nil =>
          cases hl : lookup args Prod.fst (f/2) with
          | none => simp [readBody,hf,hl] at h
          | some a =>
            have he : Body.slot a.1 a.2 = b := by simpa [readBody,hf,hl] using h
            subst b
            have hk := lookup_key args Prod.fst (f/2) a hl
            have hn : 2*(f/2)+1=f := by omega
            refine ⟨by simp [skeleton,parameter,hk,hn],[f/2],by simp [holeLabels,hf],?_⟩
            cases a
            simp [arguments,hl]
  theorem readBodyForest_sound (args : BoundArgs) :
      ∀ (ss : List Tree) (bs : List Body), readBodyForest args ss = some bs →
        skeletonForest bs = ss ∧ ∃ js, forestLabels ss = some js ∧
          argumentsForest bs = js.filterMap (lookup args Prod.fst)
    | [],bs,h => by
      have he : bs = [] := (Option.some.inj h).symm
      subst bs
      exact ⟨rfl,[],rfl,rfl⟩
    | s::ss,bs,h => by
      cases ha : readBody args s with
      | none => simp [readBodyForest,ha] at h
      | some a =>
        cases hb : readBodyForest args ss with
        | none => simp [readBodyForest,ha,hb] at h
        | some b =>
          have he : a::b = bs := by simpa [readBodyForest,ha,hb] using h
          subst bs
          obtain ⟨ea,js,hj,fa⟩ := readBody_sound args s a ha
          obtain ⟨eb,ks,hk,fb⟩ := readBodyForest_sound args ss b hb
          exact ⟨by simp [skeletonForest,ea,eb],js++ks,by simp [forestLabels,hj,hk],
            by simp [argumentsForest,fa,fb,List.filterMap_append]⟩
end

mutual
  theorem readBody_total (args : BoundArgs) :
      ∀ (s : Tree) (js : List Nat), holeLabels s = some js →
        (∀ j ∈ js, ∃ t, lookup args Prod.fst j = some t) →
        ∃ b, readBody args s = some b
    | .node f ts,js,h,hargs => by
      by_cases hf : f % 2 = 0
      · have he : forestLabels ts = some js := by simpa [holeLabels,hf] using h
        obtain ⟨bs,hb⟩ := readBodyForest_total args ts js he hargs
        exact ⟨.term (f/2) bs,by simp [readBody,hf,hb]⟩
      · cases ts with
        | cons t ts => simp [holeLabels,hf] at h
        | nil =>
          have he : [f/2]=js := by simpa [holeLabels,hf] using h
          subst js
          obtain ⟨a,ha⟩ := hargs _ List.mem_cons_self
          exact ⟨.slot a.1 a.2,by simp [readBody,hf,ha]⟩
  theorem readBodyForest_total (args : BoundArgs) :
      ∀ (ss : List Tree) (js : List Nat), forestLabels ss = some js →
        (∀ j ∈ js, ∃ t, lookup args Prod.fst j = some t) →
        ∃ bs, readBodyForest args ss = some bs
    | [],_,_,_ => ⟨[],rfl⟩
    | s::ss,js,h,hargs => by
      cases ha : holeLabels s with
      | none => simp [forestLabels,ha] at h
      | some as =>
        cases hb : forestLabels ss with
        | none => simp [forestLabels,ha,hb] at h
        | some bs =>
          have he : as++bs=js := by simpa [forestLabels,ha,hb] using h
          subst js
          obtain ⟨a,ha'⟩ := readBody_total args s as ha (fun j hj => hargs j (List.mem_append_left _ hj))
          obtain ⟨b,hb'⟩ := readBodyForest_total args ss bs hb (fun j hj => hargs j (List.mem_append_right _ hj))
          exact ⟨a::b,by simp [readBodyForest,ha',hb']⟩
end

theorem lookup_keys {args : BoundArgs} (hn : (args.map Prod.fst).Nodup) :
    (args.map Prod.fst).filterMap (lookup args Prod.fst) = args := by
  rw [List.filterMap_map]
  exact (List.filterMap_congr (fun a ha => lookup_exact hn ha)).trans List.filterMap_some

/-- A successful read of a rank-n operand uses exactly the supplied
    rank-n argument bindings, potentially in a different traversal order. -/
theorem readBody_bijective {s : Tree} {args : BoundArgs} {b : Body} {n : Nat}
    (hs : hasRank n s = true) (ha : (args.map Prod.fst).Perm (List.range n))
    (h : readBody args s = some b) : (arguments b).Perm args := by
  obtain ⟨js,hjs,hp⟩ := (hasRank_spec _ _).mp hs
  obtain ⟨_,ks,hks,he⟩ := readBody_sound args s b h
  have e : js = ks := Option.some.inj (hjs.symm.trans hks)
  subst ks
  rw [he]
  have hperm := (hp.trans ha.symm).filterMap (lookup args Prod.fst)
  rw [lookup_keys (ha.nodup_iff.mpr List.nodup_range)] at hperm
  exact hperm

theorem readBody_of_rank {s : Tree} {args : BoundArgs} {n : Nat}
    (hs : hasRank n s = true) (ha : (args.map Prod.fst).Perm (List.range n)) :
    ∃ b, readBody args s = some b := by
  obtain ⟨js,hjs,hp⟩ := (hasRank_spec _ _).mp hs
  apply readBody_total _ _ _ hjs
  intro j hj
  obtain ⟨a,ham,he⟩ := List.mem_map.mp ((hp.trans ha.symm).mem_iff.mp hj)
  exact ⟨a,he ▸ lookup_exact (ha.nodup_iff.mpr List.nodup_range) ham⟩

mutual
  def inlineOuter (env : Nat → Option Tree) : Outer → Option Template
    | .param j => some (.param j)
    | .term f ts => (inlineForest env ts).map (.term f)
    | .call i as => do
      let s ← env i
      let args ← inlineArgs env as
      (readBody args s).map (.call i)
  def inlineForest (env : Nat → Option Tree) : List Outer → Option (List Template)
    | [] => some []
    | t::ts => do
      let a ← inlineOuter env t
      let b ← inlineForest env ts
      return a::b
  def inlineArgs (env : Nat → Option Tree) : List (Nat × Outer) → Option BoundArgs
    | [] => some []
    | (j,t)::ts => do
      let a ← inlineOuter env t
      let b ← inlineArgs env ts
      return (j,a)::b
end

end P11.GroundTrees.MarkerDecoder
