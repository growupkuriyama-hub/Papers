import P11.NamedInstantiation

namespace P11.GroundTrees.MarkerDecoder

mutual
  /-- Replace external parameters by symbolic expressions. Bound parameter
      positions at calls are labels on the argument list, not binders in
      the argument expressions. -/
  def substOuter (rho : Nat → Option Outer) : Outer → Option Outer
    | .param i => rho i
    | .term f os => (substOuterForest rho os).map (.term f)
    | .call i os => (substOuterArgs rho os).map (.call i)
  def substOuterForest (rho : Nat → Option Outer) : List Outer → Option (List Outer)
    | [] => some []
    | o::os => do
      let p ← substOuter rho o
      let ps ← substOuterForest rho os
      return p::ps
  def substOuterArgs (rho : Nat → Option Outer) : List (Nat × Outer) → Option (List (Nat × Outer))
    | [] => some []
    | (j,o)::os => do
      let p ← substOuter rho o
      let ps ← substOuterArgs rho os
      return (j,p)::ps
end

mutual
  theorem eval_substOuter (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (sig : Nat → Option Tree)
      (H : ∀ i t, sig i = some t → ∃ o, rho i = some o ∧ evalDetached env o = some t) :
      ∀ o s t, SourceReady ranks env o → evalDetached env o = some s → instantiate sig s = some t →
        ∃ p, substOuter rho o = some p ∧ evalDetached env p = some t
    | .param i,s,t,hr,hs,ht => by
      have he : parameter i = s := Option.some.inj hs
      subst s
      have hdiv : (2*i+1)/2 = i := by omega
      exact H i t (by simpa [parameter,instantiate,hdiv] using ht)
    | .term f os,s,t,hr,hs,ht => by
      cases he : evalDetachedForest env os with
      | none => simp [evalDetached,he] at hs
      | some us =>
        have e : Tree.node (2*f) us = s := by simpa [evalDetached,he] using hs
        subst s
        cases hu : instantiateForest sig us with
        | none => simp [instantiate,hu] at ht
        | some vs =>
          have e' : Tree.node (2*f) vs = t := by simpa [instantiate,hu] using ht
          subst t
          obtain ⟨ps,hp,hv⟩ := eval_substOuterForest ranks env rho sig H os us vs hr.2 he hu
          exact ⟨.term f ps,by simp [substOuter,hp],by simp [evalDetached,hv]⟩
    | .call i os,s,t,hr,hs,ht => by
      cases hi : env i with
      | none => simp [evalDetached,hi] at hs
      | some body =>
        cases ha : evalDetachedArgs env os with
        | none => simp [evalDetached,hi,ha] at hs
        | some us =>
          let input (j : Nat) := (lookup us Prod.fst j).map Prod.snd
          have he : instantiate input body = some s := by simpa [evalDetached,hi,ha,input] using hs
          have ht' : instantiate (composeFill sig input) body = some t :=
            (instantiate_compose sig input body s he).symm.trans ht
          -- For legal, nondeleting calls all arguments are used. This
          -- premise is made explicit below via the environment guard.
          obtain ⟨keys,hargs,u,hu,hrank,_⟩ := hr
          have eq := Option.some.inj (hi.symm.trans hu)
          subst u
          have hkeys := evalArgs_keys env os us ha
          have hlen : us.length = os.length := by simpa using congrArg List.length hkeys
          obtain ⟨vs,hvs,hlookup⟩ := substCallArgs sig body us t
            (by simpa [hlen] using hrank) (by simpa [hkeys,hlen] using keys) ht' 
          obtain ⟨ps,hp,hv⟩ := eval_substOuterArgs ranks env rho sig H os us vs hargs ha hvs
          have ht'' : instantiate (fun j => (lookup vs Prod.fst j).map Prod.snd) body = some t := by
            exact hlookup
          exact ⟨.call i ps,by simp [substOuter,hp],by simp [evalDetached,hi,hv,ht'']⟩
  theorem eval_substOuterForest (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (sig : Nat → Option Tree)
      (H : ∀ i t, sig i = some t → ∃ o, rho i = some o ∧ evalDetached env o = some t) :
      ∀ os ss ts, SourceForestReady ranks env os → evalDetachedForest env os = some ss → instantiateForest sig ss = some ts →
        ∃ ps, substOuterForest rho os = some ps ∧ evalDetachedForest env ps = some ts
    | [],ss,ts,hr,hs,ht => by cases hs; cases ht; exact ⟨[],rfl,rfl⟩
    | o::os,ss,ts,hr,hs,ht => by
      cases ho : evalDetached env o with
      | none => simp [evalDetachedForest,ho] at hs
      | some s =>
        cases hl : evalDetachedForest env os with
        | none => simp [evalDetachedForest,ho,hl] at hs
        | some us =>
          have e : s::us = ss := by simpa [evalDetachedForest,ho,hl] using hs
          subst ss
          cases hp : instantiate sig s with
          | none => simp [instantiateForest,hp] at ht
          | some t =>
            cases hq : instantiateForest sig us with
            | none => simp [instantiateForest,hp,hq] at ht
            | some vs =>
              have e : t::vs = ts := by simpa [instantiateForest,hp,hq] using ht
              subst ts
              obtain ⟨p,hp',he⟩ := eval_substOuter ranks env rho sig H o s t hr.1 ho hp
              obtain ⟨ps,hq',hf⟩ := eval_substOuterForest ranks env rho sig H os us vs hr.2 hl hq
              exact ⟨p::ps,by simp [substOuterForest,hp',hq'],by simp [evalDetachedForest,he,hf]⟩
  theorem eval_substOuterArgs (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (sig : Nat → Option Tree)
      (H : ∀ i t, sig i = some t → ∃ o, rho i = some o ∧ evalDetached env o = some t) :
      ∀ os ss ts, SourceArgsReady ranks env os → evalDetachedArgs env os = some ss → instantiateNamed sig ss = some ts →
        ∃ ps, substOuterArgs rho os = some ps ∧ evalDetachedArgs env ps = some ts
    | [],ss,ts,hr,hs,ht => by cases hs; cases ht; exact ⟨[],rfl,rfl⟩
    | (j,o)::os,ss,ts,hr,hs,ht => by
      cases ho : evalDetached env o with
      | none => simp [evalDetachedArgs,ho] at hs
      | some s =>
        cases hl : evalDetachedArgs env os with
        | none => simp [evalDetachedArgs,ho,hl] at hs
        | some us =>
          have e : (j,s)::us = ss := by simpa [evalDetachedArgs,ho,hl] using hs
          subst ss
          cases hp : instantiate sig s with
          | none => simp [instantiateNamed,hp] at ht
          | some t =>
            cases hq : instantiateNamed sig us with
            | none => simp [instantiateNamed,hp,hq] at ht
            | some vs =>
              have e : (j,t)::vs = ts := by simpa [instantiateNamed,hp,hq] using ht
              subst ts
              obtain ⟨p,hp',he⟩ := eval_substOuter ranks env rho sig H o s t hr.1 ho hp
              obtain ⟨ps,hq',hf⟩ := eval_substOuterArgs ranks env rho sig H os us vs hr.2 hl hq
              exact ⟨(j,p)::ps,by simp [substOuterArgs,hp',hq'],by simp [evalDetachedArgs,he,hf]⟩
end

end P11.GroundTrees.MarkerDecoder
