import P11.SubstMultiplicity

namespace P11.GroundTrees.MarkerDecoder

def creditedCalls (rho : Nat → Option Outer) (cs : List (Nat × Nat)) : Nat :=
  (cs.map fun jt => (rho jt.1).elim 0 callCount).sum

@[simp] theorem creditedCalls_append (rho : Nat → Option Outer) (xs ys : List (Nat × Nat)) :
    creditedCalls rho (xs ++ ys) = creditedCalls rho xs + creditedCalls rho ys := by
  simp [creditedCalls]

theorem inlineArgs_keys (rho : Nat → Option Outer) :
    ∀ os ps, inlineSymbolicArgs rho os = some ps → ps.map Prod.fst = os.map Prod.fst
  | [],_,h => by cases h; rfl
  | (i,o)::os,ps,h => by
    cases h₁ : inlineSymbolic rho o with
    | none => simp [inlineSymbolicArgs,h₁] at h
    | some p =>
      cases h₂ : inlineSymbolicArgs rho os with
      | none => simp [inlineSymbolicArgs,h₁,h₂] at h
      | some ts =>
        have e : (i,p)::ts = ps := by simpa [inlineSymbolicArgs,h₁,h₂] using h
        subst ps
        simp [inlineArgs_keys rho os ts h₂]

mutual
  theorem inline_count (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer) (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ o p, SourceReady ranks (symbolicInput env rho) o →
        inlineSymbolic rho o = some p → callCount p = creditedCalls rho (sourceInfo o).calls
    | .param _,_,_,h => by cases h; rfl
    | .term f os,p,hr,h => by
      cases hs : inlineSymbolicForest rho os with
      | none => simp [inlineSymbolic,hs] at h
      | some ps =>
        have e : Outer.term f ps = p := by simpa [inlineSymbolic,hs] using h
        subst p
        exact inlineForest_count ranks env rho H os ps hr.2 hs
    | .call i os,p,hr,h => by
      cases hi : rho i with
      | none => simp [inlineSymbolic,hi] at h
      | some q =>
        cases hs : inlineSymbolicArgs rho os with
        | none => simp [inlineSymbolic,hi,hs] at h
        | some ps =>
          obtain ⟨hk,ha,t,ht,hrank,_⟩ := hr
          have hv : evalDetached env q = some t := by simpa [symbolicInput,hi] using ht
          have hargs := inlineArgs_keys rho os ps hs
          have hlen : ps.length = os.length := by simpa using congrArg List.length hargs
          have hpar := evaluated_params (H i q hi) hv hrank
          have hsub :
              substOuter (fun j => (lookup ps Prod.fst j).map Prod.snd) q = some p := by
            simpa [inlineSymbolic,hi,hs] using h
          rw [subst_uses_each_arg (by simpa [hargs,hlen] using hk) (by simpa [hlen] using hpar) hsub,
            inlineArgs_count ranks env rho H os ps ha hs]
          simp [creditedCalls,sourceInfo,hi]
  theorem inlineForest_count (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer) (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceForestReady ranks (symbolicInput env rho) os →
        inlineSymbolicForest rho os = some ps →
        (sourceForestInfo ps).calls.length = creditedCalls rho (sourceForestInfo os).calls
    | [],_,_,h => by cases h; rfl
    | o::os,ps,hr,h => by
      cases h₁ : inlineSymbolic rho o with
      | none => simp [inlineSymbolicForest,h₁] at h
      | some p =>
        cases h₂ : inlineSymbolicForest rho os with
        | none => simp [inlineSymbolicForest,h₁,h₂] at h
        | some ts =>
          have e : p::ts = ps := by simpa [inlineSymbolicForest,h₁,h₂] using h
          subst ps
          have h' := inline_count ranks env rho H o p hr.1 h₁
          unfold callCount at h'
          simp [sourceForestInfo,joinInfo,h',inlineForest_count ranks env rho H os ts hr.2 h₂]
  theorem inlineArgs_count (ranks : Nat → Option Nat) (env : Nat → Option Tree)
      (rho : Nat → Option Outer) (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceArgsReady ranks (symbolicInput env rho) os →
        inlineSymbolicArgs rho os = some ps →
        argumentCount ps = creditedCalls rho (sourceArgsInfo os).calls
    | [],_,_,h => by cases h; rfl
    | (i,o)::os,ps,hr,h => by
      cases h₁ : inlineSymbolic rho o with
      | none => simp [inlineSymbolicArgs,h₁] at h
      | some p =>
        cases h₂ : inlineSymbolicArgs rho os with
        | none => simp [inlineSymbolicArgs,h₁,h₂] at h
        | some ts =>
          have e : (i,p)::ts = ps := by simpa [inlineSymbolicArgs,h₁,h₂] using h
          subst ps
          have a := inline_count ranks env rho H o p hr.1 h₁
          have b := inlineArgs_count ranks env rho H os ts hr.2 h₂
          unfold callCount at a
          unfold argumentCount at b ⊢
          simp [sourceArgsInfo,joinInfo,a,b]
end

mutual
  theorem quote_no_calls : ∀ t : Tree, (sourceInfo (quoteTree t)).calls = []
    | .node f ts => by by_cases hf : f % 2 = 0 <;> simp [quoteTree,hf,sourceInfo,quoteForest_no_calls ts]
  theorem quoteForest_no_calls : ∀ ts : List Tree, (sourceForestInfo (quoteForest ts)).calls = []
    | [] => rfl
    | t::ts => by simp [quoteForest,sourceForestInfo,joinInfo,quote_no_calls t,quoteForest_no_calls ts]
end

end P11.GroundTrees.MarkerDecoder
