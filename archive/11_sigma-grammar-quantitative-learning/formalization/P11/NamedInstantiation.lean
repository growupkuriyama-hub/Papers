import P11.FreezeProfile

namespace P11.GroundTrees.MarkerDecoder

def instantiateNamed (sig : Nat → Option Tree) : List (Nat × Tree) → Option (List (Nat × Tree))
  | [] => some []
  | (j,t)::ts => do
    let u ← instantiate sig t
    let us ← instantiateNamed sig ts
    return (j,u)::us

mutual
  theorem fills_every_label (env : Nat → Option Tree) :
      ∀ s js t, holeLabels s = some js → instantiate env s = some t →
        ∀ i ∈ js, ∃ v, env i = some v
    | .node f ss,js,t,hs,ht => by
      by_cases hf : f % 2 = 0
      · have hss : forestLabels ss = some js := by simpa [holeLabels,hf] using hs
        cases h : instantiateForest env ss with
        | none => simp [instantiate,hf,h] at ht
        | some us => exact fillsForest_every_label env ss js us hss h
      · cases ss with
        | nil =>
          have hj : [f/2] = js := by simpa [holeLabels,hf] using hs
          subst js
          intro i hi
          have r : i = f/2 := by simpa using hi
          subst i
          exact ⟨t,by simpa [instantiate,hf] using ht⟩
        | cons s ss => simp [holeLabels,hf] at hs
  theorem fillsForest_every_label (env : Nat → Option Tree) :
      ∀ ss js ts, forestLabels ss = some js → instantiateForest env ss = some ts →
        ∀ i ∈ js, ∃ v, env i = some v
    | [],js,ts,hs,_ => by have h : [] = js := Option.some.inj hs; subst js; simp
    | s::ss,js,ts,hs,ht => by
      cases h₁ : holeLabels s with
      | none => simp [forestLabels,h₁] at hs
      | some is =>
        cases h₂ : forestLabels ss with
        | none => simp [forestLabels,h₁,h₂] at hs
        | some ks =>
          have e : is ++ ks = js := by simpa [forestLabels,h₁,h₂] using hs
          subst js
          cases h₃ : instantiate env s with
          | none => simp [instantiateForest,h₃] at ht
          | some t =>
            cases h₄ : instantiateForest env ss with
            | none => simp [instantiateForest,h₃,h₄] at ht
            | some us =>
              intro i hi
              exact (List.mem_append.mp hi).elim (fills_every_label env s is t h₁ h₃ i)
                (fillsForest_every_label env ss ks us h₂ h₄ i)
end

theorem evalArgs_keys (env : Nat → Option Tree) :
    ∀ os ts, evalDetachedArgs env os = some ts → ts.map Prod.fst = os.map Prod.fst
  | [],ts,h => by cases h; rfl
  | (i,o)::os,ts,h => by
    cases ho : evalDetached env o with
    | none => simp [evalDetachedArgs,ho] at h
    | some t =>
      cases hs : evalDetachedArgs env os with
      | none => simp [evalDetachedArgs,ho,hs] at h
      | some us =>
        have e : (i,t)::us = ts := by simpa [evalDetachedArgs,ho,hs] using h
        subst ts
        simp [evalArgs_keys env os us hs]

theorem instantiateNamed_spec (sig : Nat → Option Tree) :
    ∀ us, (∀ a ∈ us, ∃ t, instantiate sig a.2 = some t) →
      ∃ vs, instantiateNamed sig us = some vs ∧
        ∀ j, (lookup vs Prod.fst j).map Prod.snd =
          composeFill sig (fun i => (lookup us Prod.fst i).map Prod.snd) j
  | [],_ => ⟨[],rfl,by simp [composeFill,lookup]⟩
  | (i,s)::us,H => by
    obtain ⟨t,ht⟩ := H _ List.mem_cons_self
    obtain ⟨vs,hvs,hl⟩ := instantiateNamed_spec sig us (fun a ha => H a (List.mem_cons_of_mem _ ha))
    refine ⟨(i,t)::vs,by simp [instantiateNamed,ht,hvs],?_⟩
    intro j
    by_cases e : i = j
    · simp [lookup,e,composeFill,ht]
    · simpa [lookup,e,composeFill] using hl j

theorem substCallArgs (sig : Nat → Option Tree) (body : Tree) (us : List (Nat × Tree)) (t : Tree)
    (hr : hasRank us.length body = true)
    (hk : (us.map Prod.fst).Perm (List.range us.length))
    (ht : instantiate (composeFill sig (fun j => (lookup us Prod.fst j).map Prod.snd)) body = some t) :
    ∃ vs, instantiateNamed sig us = some vs ∧
      instantiate (fun j => (lookup vs Prod.fst j).map Prod.snd) body = some t := by
  obtain ⟨js,hjs,hpr⟩ := (hasRank_spec _ _).mp hr
  obtain ⟨vs,hvs,he⟩ := instantiateNamed_spec sig us (by
    intro a ha
    have hn := hk.nodup_iff.mpr (List.nodup_range)
    have hm := (hpr.trans hk.symm).mem_iff.mpr (List.mem_map_of_mem ha)
    obtain ⟨w,hw⟩ := fills_every_label _ _ _ _ hjs ht _ hm
    exact ⟨w,by simpa [composeFill,lookup_exact hn ha] using hw⟩)
  exact ⟨vs,hvs,by simpa only [funext he] using ht⟩

end P11.GroundTrees.MarkerDecoder
