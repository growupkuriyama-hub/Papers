import P11.InlineReadiness

namespace P11.GroundTrees.MarkerDecoder

mutual
  def quoteTree : Tree → Outer
    | .node f ts => if f % 2 = 0 then .term (f/2) (quoteForest ts) else .param (f/2)
  def quoteForest : List Tree → List Outer
    | [] => []
    | t::ts => quoteTree t :: quoteForest ts
end

mutual
  theorem quote_ok (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ t, alphabetTree ranks t →
        SourceReady ranks env (quoteTree t) ∧ evalDetached env (quoteTree t) = some t
    | .node f ts,h => by
      by_cases hf : f % 2 = 0
      · obtain ⟨hn,ha⟩ : ranks (f/2) = some ts.length ∧ alphabetForest ranks ts := by
          simpa [alphabetTree,hf] using h
        obtain ⟨hq,he,hl⟩ := quoteForest_ok ranks env ts ha
        have eq : 2*(f/2) = f := by omega
        exact ⟨by simp [quoteTree,hf,SourceReady,hq,hl,hn],
          by simp [quoteTree,hf,evalDetached,he,eq]⟩
      · have ht : ts = [] := by simpa [alphabetTree,hf] using h
        subst ts
        have eq : 2*(f/2)+1 = f := by omega
        exact ⟨by simp [quoteTree,hf,SourceReady],by simp [quoteTree,hf,evalDetached,parameter,eq]⟩
  theorem quoteForest_ok (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
      ∀ ts, alphabetForest ranks ts →
        SourceForestReady ranks env (quoteForest ts) ∧
        evalDetachedForest env (quoteForest ts) = some ts ∧ (quoteForest ts).length = ts.length
    | [],_ => ⟨trivial,rfl,rfl⟩
    | t::ts,h => by
      obtain ⟨ht,he⟩ := quote_ok ranks env t h.1
      obtain ⟨hs,hy,hl⟩ := quoteForest_ok ranks env ts h.2
      exact ⟨⟨ht,hs⟩,by simp [quoteForest,evalDetachedForest,he,hy],by simp [quoteForest,hl]⟩
end

mutual
  theorem instantiate_identity_on (env : Nat → Option Tree) :
      ∀ t js, holeLabels t = some js → (∀ j ∈ js, env j = some (parameter j)) →
        instantiate env t = some t
    | .node f ts,js,h,he => by
      by_cases hf : f % 2 = 0
      · have hh : forestLabels ts = some js := by simpa [holeLabels,hf] using h
        simp [instantiate,hf,instantiateForest_identity_on env ts js hh he]
      · cases ts with
        | nil =>
          have hh : [f/2] = js := by simpa [holeLabels,hf] using h
          subst js
          have hj := he _ List.mem_cons_self
          have eq : 2*(f/2)+1 = f := by omega
          simpa [instantiate,hf,parameter,eq] using hj
        | cons t ts => simp [holeLabels,hf] at h
  theorem instantiateForest_identity_on (env : Nat → Option Tree) :
      ∀ ts js, forestLabels ts = some js → (∀ j ∈ js, env j = some (parameter j)) →
        instantiateForest env ts = some ts
    | [],_,_,_ => rfl
    | t::ts,js,h,he => by
      cases h₁ : holeLabels t with
      | none => simp [forestLabels,h₁] at h
      | some is =>
        cases h₂ : forestLabels ts with
        | none => simp [forestLabels,h₁,h₂] at h
        | some ks =>
          have hh : is ++ ks = js := by simpa [forestLabels,h₁,h₂] using h
          subst js
          have ht := instantiate_identity_on env t is h₁ (fun i hi => he i (List.mem_append_left _ hi))
          have hs := instantiateForest_identity_on env ts ks h₂ (fun i hi => he i (List.mem_append_right _ hi))
          simp [instantiateForest,ht,hs]
end

def formalArgs (j : Nat) : List (Nat × Outer) := (List.range j).map fun i => (i,.param i)

def identitySource (j : Nat) : Outer := .call 0 (formalArgs j)

private theorem formalArgs_keys (j : Nat) : (formalArgs j).map Prod.fst = List.range j := by
  simp [formalArgs,List.map_map,Function.comp_def]

private theorem formalArgs_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) :
    ∀ is : List Nat, SourceArgsReady ranks env (is.map fun i => (i,.param i))
  | [] => trivial
  | _::is => ⟨trivial,formalArgs_ready ranks env is⟩

private theorem eval_formalArgs (env : Nat → Option Tree) :
    ∀ is : List Nat, evalDetachedArgs env (is.map fun i => (i,.param i)) =
      some (is.map fun i => (i,parameter i))
  | [] => rfl
  | _::is => by simp [evalDetachedArgs,evalDetached,eval_formalArgs env is]

theorem identitySource_correct {ranks : Nat → Option Nat} {j : Nat} (x : LegalValue ranks j) :
    SourceReady ranks (unaryInput x.val) (identitySource j) ∧
    evalDetached (unaryInput x.val) (identitySource j) = some x.val.val := by
  constructor
  · have hl : (formalArgs j).length = j := by simp [formalArgs]
    refine ⟨by rw [formalArgs_keys,hl],formalArgs_ready _ _ _,x.val.val,rfl,?_ ,x.property⟩
    rw [hl]
    exact x.val.property
  · simp only [identitySource,evalDetached,unaryInput,if_pos rfl,formalArgs,eval_formalArgs]
    obtain ⟨js,hjs,hp⟩ := (hasRank_spec _ _).mp x.val.property
    apply instantiate_identity_on _ _ js hjs
    intro i hi
    let vs := (List.range j).map (fun l => (l,parameter l))
    have hk : (vs.map Prod.fst) = List.range j := by simp [vs,List.map_map,Function.comp_def]
    have hn : (vs.map Prod.fst).Nodup := hk ▸ List.nodup_range
    have hm : (i,parameter i) ∈ vs := List.mem_map_of_mem (hp.mem_iff.mp hi)
    change (lookup vs Prod.fst i).map Prod.snd = some (parameter i)
    simp [lookup_exact hn hm]

end P11.GroundTrees.MarkerDecoder
