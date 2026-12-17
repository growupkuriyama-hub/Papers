import P11.InstantiateCompose

namespace P11.GroundTrees.MarkerDecoder

mutual
  /-- Substitute symbolic arguments into the skeleton of a fixed operand.
      Parameter nodes select by their label; there is no assumption about
      the left-to-right order of the holes. -/
  def pasteOuter (args : List (Nat × Outer)) : Tree → Option Outer
    | .node f ts =>
      if f % 2 = 0 then (pasteOuterForest args ts).map (.term (f/2))
      else if ts.isEmpty then (lookup args Prod.fst (f/2)).map Prod.snd else none
  def pasteOuterForest (args : List (Nat × Outer)) : List Tree → Option (List Outer)
    | [] => some []
    | t::ts => do
      let a ← pasteOuter args t
      let as ← pasteOuterForest args ts
      return a::as
end

theorem evalArgs_lookup (env : Nat → Option Tree) :
    ∀ args as, evalDetachedArgs env args = some as → ∀ i,
      ((lookup args Prod.fst i).map Prod.snd).bind (evalDetached env) =
        (lookup as Prod.fst i).map Prod.snd
  | [],as,h,i => by cases h; rfl
  | (j,o)::os,as,h,i => by
    cases ho : evalDetached env o with
    | none => simp [evalDetachedArgs,ho] at h
    | some t =>
      cases hs : evalDetachedArgs env os with
      | none => simp [evalDetachedArgs,ho,hs] at h
      | some ts =>
        have he : (j,t)::ts = as := by simpa [evalDetachedArgs,ho,hs] using h
        subst as
        by_cases hij : j = i
        · simp [lookup,hij,ho]
        · simpa [lookup,hij] using evalArgs_lookup env os ts hs i

mutual
  theorem paste_eval (env : Nat → Option Tree) (args : List (Nat × Outer))
      (as : List (Nat × Tree)) (ha : evalDetachedArgs env args = some as) :
      ∀ t,
        (pasteOuter args t).bind (evalDetached env) =
          instantiate (fun i => (lookup as Prod.fst i).map Prod.snd) t
    | .node f ts => by
      by_cases hf : f % 2 = 0
      · have hn : 2*(f/2) = f := by omega
        have hs := pasteForest_eval env args as ha ts
        cases h : pasteOuterForest args ts with
        | none =>
          simp [h] at hs
          simp [pasteOuter,instantiate,hf,h,← hs]
        | some ws =>
          simp [h] at hs
          simp [pasteOuter,instantiate,hf,h,evalDetached,hn,← hs]
      · cases ts with
        | nil => simpa [pasteOuter,instantiate,hf] using evalArgs_lookup env args as ha (f/2)
        | cons t ts => simp [pasteOuter,instantiate,hf]
  theorem pasteForest_eval (env : Nat → Option Tree) (args : List (Nat × Outer))
      (as : List (Nat × Tree)) (ha : evalDetachedArgs env args = some as) :
      ∀ ts, (pasteOuterForest args ts).bind (evalDetachedForest env) =
        instantiateForest (fun i => (lookup as Prod.fst i).map Prod.snd) ts
    | [] => rfl
    | t::ts => by
      have ht := paste_eval env args as ha t
      have hs := pasteForest_eval env args as ha ts
      cases h₁ : pasteOuter args t <;> cases h₂ : pasteOuterForest args ts <;>
        simp [h₁,h₂] at ht hs <;>
        simp [pasteOuterForest,instantiateForest,h₁,h₂,← ht,← hs,evalDetachedForest]
end

mutual
  /-- Freeze all calls for which a value is supplied, leaving genuinely
      unknown calls symbolic. Recurse on the arguments *before* freezing,
      so a marked operand inside a fixed operand's arguments survives. -/
  def freezeOuter (fixed : Nat → Option Tree) : Outer → Option Outer
    | .param i => some (.param i)
    | .term f ts => (freezeForest fixed ts).map (.term f)
    | .call i args => do
      let as ← freezeArgs fixed args
      match fixed i with
      | none => return .call i as
      | some t => pasteOuter as t
  def freezeForest (fixed : Nat → Option Tree) : List Outer → Option (List Outer)
    | [] => some []
    | t::ts => do
      let a ← freezeOuter fixed t
      let as ← freezeForest fixed ts
      return a::as
  def freezeArgs (fixed : Nat → Option Tree) : List (Nat × Outer) → Option (List (Nat × Outer))
    | [] => some []
    | (j,t)::ts => do
      let a ← freezeOuter fixed t
      let as ← freezeArgs fixed ts
      return (j,a)::as
end

mutual
  /-- Exact extensional specialization: the same frozen syntax can be
      evaluated under *every* environment that extends the fixed operands.
      No chosen valuation of the remaining symbolic calls is used by freeze. -/
  theorem freeze_eval (fixed env : Nat → Option Tree)
      (H : ∀ i t, fixed i = some t → env i = some t) :
      ∀ o w, evalDetached env o = some w →
        ∃ f, freezeOuter fixed o = some f ∧ evalDetached env f = some w
    | .param i,_,he => ⟨.param i,rfl,he⟩
    | .term i os,w,he => by
      cases hh : evalDetachedForest env os with
      | none => simp [evalDetached,hh] at he
      | some ts =>
        have heq : Tree.node (2*i) ts = w := by simpa [evalDetached,hh] using he
        subst w
        obtain ⟨fs,hf,hy⟩ := freezeForest_eval fixed env H os ts hh
        exact ⟨.term i fs,by simp [freezeOuter,hf],by simp [evalDetached,hy]⟩
    | .call i os,w,he => by
      cases hi : env i with
      | none => simp [evalDetached,hi] at he
      | some t =>
        cases hh : evalDetachedArgs env os with
        | none => simp [evalDetached,hi,hh] at he
        | some as =>
          obtain ⟨fs,hf,hy⟩ := freezeArgs_eval fixed env H os as hh
          have hw : instantiate (fun j => (lookup as Prod.fst j).map Prod.snd) t = some w := by
            simpa [evalDetached,hi,hh] using he
          cases h : fixed i with
          | none => exact ⟨.call i fs,by simp [freezeOuter,hf,h],by simp [evalDetached,hi,hy,hw]⟩
          | some u =>
            have eq : t = u := Option.some.inj (hi.symm.trans (H i u h))
            subst u
            have hp := (paste_eval env fs as hy t).trans hw
            cases hq : pasteOuter fs t with
            | none => simp [hq] at hp
            | some f => exact ⟨f,by simp [freezeOuter,hf,h,hq],by simpa [hq] using hp⟩
  theorem freezeForest_eval (fixed env : Nat → Option Tree)
      (H : ∀ i t, fixed i = some t → env i = some t) :
      ∀ os ts, evalDetachedForest env os = some ts →
        ∃ fs, freezeForest fixed os = some fs ∧ evalDetachedForest env fs = some ts
    | [],ts,h => ⟨[],rfl,h⟩
    | o::os,ts,h => by
      cases ht : evalDetached env o with
      | none => simp [evalDetachedForest,ht] at h
      | some t =>
        cases hs : evalDetachedForest env os with
        | none => simp [evalDetachedForest,ht,hs] at h
        | some ys =>
          have he : t::ys = ts := by simpa [evalDetachedForest,ht,hs] using h
          subst ts
          obtain ⟨f,hf,he⟩ := freeze_eval fixed env H o t ht
          obtain ⟨fs,hfs,hes⟩ := freezeForest_eval fixed env H os ys hs
          exact ⟨f::fs,by simp [freezeForest,hf,hfs],by simp [evalDetachedForest,he,hes]⟩
  theorem freezeArgs_eval (fixed env : Nat → Option Tree)
      (H : ∀ i t, fixed i = some t → env i = some t) :
      ∀ os ts, evalDetachedArgs env os = some ts →
        ∃ fs, freezeArgs fixed os = some fs ∧ evalDetachedArgs env fs = some ts
    | [],ts,h => ⟨[],rfl,h⟩
    | (j,o)::os,ts,h => by
      cases ht : evalDetached env o with
      | none => simp [evalDetachedArgs,ht] at h
      | some t =>
        cases hs : evalDetachedArgs env os with
        | none => simp [evalDetachedArgs,ht,hs] at h
        | some ys =>
          have he : (j,t)::ys = ts := by simpa [evalDetachedArgs,ht,hs] using h
          subst ts
          obtain ⟨f,hf,he⟩ := freeze_eval fixed env H o t ht
          obtain ⟨fs,hfs,hes⟩ := freezeArgs_eval fixed env H os ys hs
          exact ⟨(j,f)::fs,by simp [freezeArgs,hf,hfs],by simp [evalDetachedArgs,he,hes]⟩
end

theorem frozen_same_on_all_successes (fixed : Nat → Option Tree) (o f : Outer)
    (hf : freezeOuter fixed o = some f) (env : Nat → Option Tree)
    (H : ∀ i t, fixed i = some t → env i = some t) {w : Tree}
    (hw : evalDetached env o = some w) : evalDetached env f = some w := by
  obtain ⟨g,hg,he⟩ := freeze_eval fixed env H o w hw
  exact (Option.some.inj (hg.symm.trans hf)) ▸ he

end P11.GroundTrees.MarkerDecoder
