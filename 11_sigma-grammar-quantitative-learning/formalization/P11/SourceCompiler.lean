import P11.SourceInliningSemantics

namespace P11.GroundTrees.MarkerDecoder

mutual
  def sourceInfo : Outer → Info
    | .param j => ⟨[],[j],true⟩
    | .term _ ts => sourceForestInfo ts
    | .call i as =>
      let a := sourceArgsInfo as
      ⟨(i,as.length)::a.calls,a.params,true⟩
  def sourceForestInfo : List Outer → Info
    | [] => emptyInfo
    | t::ts => joinInfo (sourceInfo t) (sourceForestInfo ts)
  def sourceArgsInfo : List (Nat × Outer) → Info
    | [] => emptyInfo
    | (_,t)::ts => joinInfo (sourceInfo t) (sourceArgsInfo ts)
end

mutual
  /- Independent readiness conditions for source syntax and operand trees.
     No condition mentions the encoder, its result or the marker search. -/
  def SourceReady (ranks : Nat → Option Nat) (env : Nat → Option Tree) : Outer → Prop
    | .param _ => True
    | .term f ts => ranks f = some ts.length ∧ SourceForestReady ranks env ts
    | .call i as =>
      (as.map Prod.fst).Perm (List.range as.length) ∧
      SourceArgsReady ranks env as ∧
      ∃ s, env i = some s ∧ hasRank as.length s = true ∧ alphabetTree ranks s
  def SourceForestReady (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      List Outer → Prop
    | [] => True
    | t::ts => SourceReady ranks env t ∧ SourceForestReady ranks env ts
  def SourceArgsReady (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      List (Nat × Outer) → Prop
    | [] => True
    | (_,t)::ts => SourceReady ranks env t ∧ SourceArgsReady ranks env ts
end

def argumentCalls (ranks : Nat → Option Nat) (ts : BoundArgs) : List (Nat × Nat) :=
  ts.flatMap fun t => (inspect ranks t.2).calls

def argumentParams (ranks : Nat → Option Nat) (ts : BoundArgs) : List Nat :=
  ts.flatMap fun t => (inspect ranks t.2).params

mutual
  theorem inspectBody_args (ranks : Nat → Option Nat) :
      ∀ b : Body, (inspectBody ranks b).calls = argumentCalls ranks (arguments b) ∧
        (inspectBody ranks b).params = argumentParams ranks (arguments b)
    | .slot j t => by simp [inspectBody,arguments,argumentCalls,argumentParams]
    | .term f bs => inspectBodyForest_args ranks bs
  theorem inspectBodyForest_args (ranks : Nat → Option Nat) :
      ∀ bs : List Body, (inspectBodyForest ranks bs).calls = argumentCalls ranks (argumentsForest bs) ∧
        (inspectBodyForest ranks bs).params = argumentParams ranks (argumentsForest bs)
    | [] => ⟨rfl,rfl⟩
    | b::bs => by
      obtain ⟨h₁,h₂⟩ := inspectBody_args ranks b
      obtain ⟨h₃,h₄⟩ := inspectBodyForest_args ranks bs
      constructor
      · simpa [inspectBodyForest,joinInfo,argumentCalls,argumentsForest,List.flatMap_append] using
          congrArg₂ List.append h₁ h₃
      · simpa [inspectBodyForest,joinInfo,argumentParams,argumentsForest,List.flatMap_append] using
          congrArg₂ List.append h₂ h₄
end

mutual
  theorem inline_total (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ o : Outer, SourceReady ranks env o →
        ∃ t, inlineOuter env o = some t ∧ localValid ranks t ∧
          (inspect ranks t).calls.Perm (sourceInfo o).calls ∧
          (inspect ranks t).params.Perm (sourceInfo o).params
    | .param j, _ => ⟨.param j,rfl,True.intro,List.Perm.refl _,List.Perm.refl _⟩
    | .term f os,h => by
      obtain ⟨ts,h₁,h₂,h₃,h₄,h₅⟩ := inlineForest_total ranks env os h.2
      exact ⟨.term f ts,by simp [inlineOuter,h₁],⟨by rw [h₅]; exact h.1,h₂⟩,h₃,h₄⟩
    | .call i os,h => by
      obtain ⟨kOk,ready,s,hs,hr,hl⟩ := h
      obtain ⟨args,ha,hk,hlocal,hcalls,hparams⟩ := inlineArgs_total ranks env os ready
      have kOk' : (args.map Prod.fst).Perm (List.range os.length) := hk.symm ▸ kOk
      obtain ⟨b,hb⟩ := readBody_of_rank hr kOk'
      have hperm := readBody_bijective hr kOk' hb
      have hlen : (arguments b).length = os.length :=
        hperm.length_eq.trans (by simpa using congrArg List.length hk.symm)
      have hlabels : ((arguments b).map Prod.fst).Perm (List.range ((arguments b).map Prod.fst).length) := by
        rw [List.length_map,hlen]
        exact (hperm.map Prod.fst).trans kOk'
      have hbody : localValidBody ranks b := readBody_local ranks args hlocal s b hl hb
      obtain ⟨he,hp⟩ := inspectBody_args ranks b
      refine ⟨.call i b,by simp [inlineOuter,hs,ha,hb],⟨hlabels,hbody⟩,?_ ,?_⟩
      · simp only [inspect,sourceInfo,List.length_map,hlen,he]
        apply List.Perm.cons
        exact (hperm.flatMap_right (fun (t : Nat × Template) => (inspect ranks t.2).calls)).trans hcalls
      · simp only [inspect,sourceInfo,hp]
        exact (hperm.flatMap_right (fun (t : Nat × Template) => (inspect ranks t.2).params)).trans hparams
  theorem inlineForest_total (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ os : List Outer, SourceForestReady ranks env os →
        ∃ ts, inlineForest env os = some ts ∧ localValidForest ranks ts ∧
          (inspectForest ranks ts).calls.Perm (sourceForestInfo os).calls ∧
          (inspectForest ranks ts).params.Perm (sourceForestInfo os).params ∧
          ts.length = os.length
    | [],_ => ⟨[],rfl,True.intro,List.Perm.refl _,List.Perm.refl _,rfl⟩
    | o::os,h => by
      obtain ⟨t,ha,hb,hc,hd⟩ := inline_total ranks env o h.1
      obtain ⟨ts,h₁,h₂,h₃,h₄,h₅⟩ := inlineForest_total ranks env os h.2
      exact ⟨t::ts,by simp [inlineForest,ha,h₁],⟨hb,h₂⟩,hc.append h₃,hd.append h₄,
        by simp [h₅]⟩
  theorem inlineArgs_total (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ os : List (Nat × Outer), SourceArgsReady ranks env os →
        ∃ ts, inlineArgs env os = some ts ∧ os.map Prod.fst = ts.map Prod.fst ∧
          (∀ a ∈ ts, localValid ranks a.2) ∧
          (argumentCalls ranks ts).Perm (sourceArgsInfo os).calls ∧
          (argumentParams ranks ts).Perm (sourceArgsInfo os).params
    | [],_ => ⟨[],rfl,rfl,by simp,List.Perm.refl _,List.Perm.refl _⟩
    | (j,o)::os,h => by
      obtain ⟨t,ha,hb,hc,hd⟩ := inline_total ranks env o h.1
      obtain ⟨ts,h₁,h₂,h₃,h₄,h₅⟩ := inlineArgs_total ranks env os h.2
      refine ⟨(j,t)::ts,by simp [inlineArgs,ha,h₁],by simp [h₂],?_ ,hc.append h₄,hd.append h₅⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact h₃ x hx
end

/-- Every independently well-formed source expression has an actual
    encoding that appears in the bounded marker search. -/
theorem compile_source (ranks : Nat → Option Nat) (env : Nat → Option Tree)
    (ks : List Nat) (rank : Nat) (o : Outer) (h : SourceReady ranks env o)
    (hc : (sourceInfo o).calls.Perm (expectedProfile ks))
    (hp : (sourceInfo o).params.Perm (List.range rank)) :
    ∃ t, inlineOuter env o = some t ∧ evalDetached env o = some (expand t) ∧
      t ∈ recoveredTemplates ranks ks rank (expand t) := by
  obtain ⟨t,he,hl,ha,hb⟩ := inline_total ranks env o h
  have hv := (valid_profile_spec _ _ _ _).mpr ⟨hl,ha.trans hc,hb.trans hp⟩
  exact ⟨t,he,inline_evaluates env o t he,recoveredTemplates_complete hv⟩

end P11.GroundTrees.MarkerDecoder
