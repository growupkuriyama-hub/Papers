import P11.OuterSubstitution

namespace P11.GroundTrees.MarkerDecoder

mutual
  /-- Expand every called operand using symbolic code instead of a value.
      The only calls left are those in the supplied operand code. -/
  def inlineSymbolic (rho : Nat → Option Outer) : Outer → Option Outer
    | .param i => some (.param i)
    | .term f os => (inlineSymbolicForest rho os).map (.term f)
    | .call i os => do
      let op ← rho i
      let args ← inlineSymbolicArgs rho os
      substOuter (fun j => (lookup args Prod.fst j).map Prod.snd) op
  def inlineSymbolicForest (rho : Nat → Option Outer) : List Outer → Option (List Outer)
    | [] => some []
    | o::os => do
      let p ← inlineSymbolic rho o
      let ps ← inlineSymbolicForest rho os
      return p::ps
  def inlineSymbolicArgs (rho : Nat → Option Outer) : List (Nat × Outer) → Option (List (Nat × Outer))
    | [] => some []
    | (j,o)::os => do
      let p ← inlineSymbolic rho o
      let ps ← inlineSymbolicArgs rho os
      return (j,p)::ps
end

def symbolicInput (env : Nat → Option Tree) (rho : Nat → Option Outer) (i : Nat) : Option Tree :=
  (rho i).bind (evalDetached env)

mutual
  theorem inlineSymbolic_eval (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ o t, evalDetached (symbolicInput env rho) o = some t →
        ∃ p, inlineSymbolic rho o = some p ∧ evalDetached env p = some t
    | .param i,t,ht => ⟨.param i,rfl,ht⟩
    | .term f os,t,ht => by
      cases h : evalDetachedForest (symbolicInput env rho) os with
      | none => simp [evalDetached,h] at ht
      | some ts =>
        have e : Tree.node (2*f) ts = t := by simpa [evalDetached,h] using ht
        subst t
        obtain ⟨ps,hp,hs⟩ := inlineSymbolicForest_eval ranks env rho H os ts h
        exact ⟨.term f ps,by simp [inlineSymbolic,hp],by simp [evalDetached,hs]⟩
    | .call i os,t,ht => by
      cases hi : rho i with
      | none => simp [evalDetached,symbolicInput,hi] at ht
      | some p =>
        cases hv : evalDetached env p with
        | none => simp [evalDetached,symbolicInput,hi,hv] at ht
        | some u =>
          cases ha : evalDetachedArgs (symbolicInput env rho) os with
          | none => simp [evalDetached,symbolicInput,hi,hv,ha] at ht
          | some as =>
            obtain ⟨ps,hps,hs⟩ := inlineSymbolicArgs_eval ranks env rho H os as ha
            let lookupOuter (j : Nat) := (lookup ps Prod.fst j).map Prod.snd
            let lookupTree (j : Nat) := (lookup as Prod.fst j).map Prod.snd
            have ht' : instantiate lookupTree u = some t := by
              simpa [evalDetached,symbolicInput,hi,hv,ha,lookupTree] using ht
            have hcon (j) (w) (hw : lookupTree j = some w) :
                ∃ o, lookupOuter j = some o ∧ evalDetached env o = some w := by
              have heq := evalArgs_lookup env ps as hs j
              change (lookupOuter j).bind (evalDetached env) = lookupTree j at heq
              rw [hw] at heq
              cases h : lookupOuter j with
              | none => simp [h] at heq
              | some o => exact ⟨o,rfl,by simpa [h] using heq⟩
            obtain ⟨v,hv',ht''⟩ := eval_substOuter ranks env lookupOuter lookupTree
              hcon p u t (H i p hi) hv ht'
            exact ⟨v,by simpa [inlineSymbolic,hi,hps,lookupOuter] using hv',ht''⟩
  theorem inlineSymbolicForest_eval (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer) (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ts, evalDetachedForest (symbolicInput env rho) os = some ts →
        ∃ ps, inlineSymbolicForest rho os = some ps ∧ evalDetachedForest env ps = some ts
    | [],ts,h => ⟨[],rfl,h⟩
    | o::os,ts,h => by
      cases ho : evalDetached (symbolicInput env rho) o with
      | none => simp [evalDetachedForest,ho] at h
      | some t =>
        cases hs : evalDetachedForest (symbolicInput env rho) os with
        | none => simp [evalDetachedForest,ho,hs] at h
        | some us =>
          have e : t::us = ts := by simpa [evalDetachedForest,ho,hs] using h
          subst ts
          obtain ⟨p,hp,ht⟩ := inlineSymbolic_eval ranks env rho H o t ho
          obtain ⟨ps,hps,hus⟩ := inlineSymbolicForest_eval ranks env rho H os us hs
          exact ⟨p::ps,by simp [inlineSymbolicForest,hp,hps],by simp [evalDetachedForest,ht,hus]⟩
  theorem inlineSymbolicArgs_eval (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer) (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ts, evalDetachedArgs (symbolicInput env rho) os = some ts →
        ∃ ps, inlineSymbolicArgs rho os = some ps ∧ evalDetachedArgs env ps = some ts
    | [],ts,h => ⟨[],rfl,h⟩
    | (j,o)::os,ts,h => by
      cases ho : evalDetached (symbolicInput env rho) o with
      | none => simp [evalDetachedArgs,ho] at h
      | some t =>
        cases hs : evalDetachedArgs (symbolicInput env rho) os with
        | none => simp [evalDetachedArgs,ho,hs] at h
        | some us =>
          have e : (j,t)::us = ts := by simpa [evalDetachedArgs,ho,hs] using h
          subst ts
          obtain ⟨p,hp,ht⟩ := inlineSymbolic_eval ranks env rho H o t ho
          obtain ⟨ps,hps,hus⟩ := inlineSymbolicArgs_eval ranks env rho H os us hs
          exact ⟨(j,p)::ps,by simp [inlineSymbolicArgs,hp,hps],by simp [evalDetachedArgs,ht,hus]⟩
end

theorem inline_agrees_all (ranks : Nat → Option Nat) (rho : Nat → Option Outer)
    {o p : Outer} (hp : inlineSymbolic rho o = some p) (env : Nat → Option Tree)
    (H : ∀ i q, rho i = some q → SourceReady ranks env q) {t : Tree}
    (ht : evalDetached (symbolicInput env rho) o = some t) :
    evalDetached env p = some t := by
  obtain ⟨q,hq,he⟩ := inlineSymbolic_eval ranks env rho H o t ht
  exact (Option.some.inj (hq.symm.trans hp)) ▸ he

end P11.GroundTrees.MarkerDecoder
