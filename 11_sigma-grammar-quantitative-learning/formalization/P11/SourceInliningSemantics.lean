import P11.SourceInlining

namespace P11.GroundTrees.MarkerDecoder

theorem lookup_map_payload {A B : Type} (f : A → B) (xs : List (Nat × A)) (k : Nat) :
    lookup (xs.map (fun p => (p.1,f p.2))) Prod.fst k =
      (lookup xs Prod.fst k).map (fun p => (p.1,f p.2)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = k <;> simp [lookup,h,ih]

theorem lookup_mem_key {A : Type} (xs : List (Nat × A)) (j : Nat) (a : Nat × A)
    (h : lookup xs Prod.fst j = some a) : a ∈ xs ∧ a.1 = j := by
  induction xs with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    by_cases he : x.1 = j
    · have hx : x = a := by simpa [lookup,he] using h
      subst a
      exact ⟨List.mem_cons_self,he⟩
    · have hh := ih (by simpa [lookup,he] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

mutual
  theorem inline_evaluates (env : Nat → Option Tree) :
      ∀ (o : Outer) (t : Template), inlineOuter env o = some t →
        evalDetached env o = some (expand t)
    | .param _, t, h => by
      have he := Option.some.inj h
      subst t
      rfl
    | .term f os,t,h => by
      cases ho : inlineForest env os with
      | none => simp [inlineOuter,ho] at h
      | some ts =>
        have he : Template.term f ts = t := by simpa [inlineOuter,ho] using h
        subst t
        simp [evalDetached,expand,inlineForest_evaluates env os ts ho]
    | .call i os,t,h => by
      cases hs : env i with
      | none => simp [inlineOuter,hs] at h
      | some s =>
        cases ha : inlineArgs env os with
        | none => simp [inlineOuter,hs,ha] at h
        | some as =>
          cases hb : readBody as s with
          | none => simp [inlineOuter,hs,ha,hb] at h
          | some b =>
            have he : Template.call i b = t := by simpa [inlineOuter,hs,ha,hb] using h
            subst t
            obtain ⟨he,js,_,hj⟩ := readBody_sound as s b hb
            simp only [evalDetached,hs,inlineArgs_evaluates env os as ha,Option.bind_some,expand]
            rw [← he]
            apply instantiate_skeleton
            intro jt hm
            rw [hj] at hm
            obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hm
            have hk := (lookup_mem_key as z jt hz).2
            simp [lookup_map_payload,hk,hz]
  theorem inlineForest_evaluates (env : Nat → Option Tree) :
      ∀ (os : List Outer) (ts : List Template), inlineForest env os = some ts →
        evalDetachedForest env os = some (expandForest ts)
    | [],ts,h => by
      have he : [] = ts := Option.some.inj h
      subst ts
      rfl
    | o::os,ts,h => by
      cases ha : inlineOuter env o with
      | none => simp [inlineForest,ha] at h
      | some t =>
        cases hb : inlineForest env os with
        | none => simp [inlineForest,ha,hb] at h
        | some us =>
          have he : t::us = ts := by simpa [inlineForest,ha,hb] using h
          subst ts
          simp [evalDetachedForest,expandForest,inline_evaluates env o t ha,
            inlineForest_evaluates env os us hb]
  theorem inlineArgs_evaluates (env : Nat → Option Tree) :
      ∀ (os : List (Nat × Outer)) (as : BoundArgs), inlineArgs env os = some as →
        evalDetachedArgs env os = some (as.map (fun a => (a.1,expand a.2)))
    | [],as,h => by
      have he : [] = as := Option.some.inj h
      subst as
      rfl
    | (j,o)::os,as,h => by
      cases ha : inlineOuter env o with
      | none => simp [inlineArgs,ha] at h
      | some t =>
        cases hb : inlineArgs env os with
        | none => simp [inlineArgs,ha,hb] at h
        | some us =>
          have he : (j,t)::us = as := by simpa [inlineArgs,ha,hb] using h
          subst as
          simp [evalDetachedArgs,inline_evaluates env o t ha,inlineArgs_evaluates env os us hb]
end

mutual
  def alphabetTree (ranks : Nat → Option Nat) : Tree → Prop
    | .node f ts =>
      if f % 2 = 0 then ranks (f/2) = some ts.length ∧ alphabetForest ranks ts
      else ts = []
  def alphabetForest (ranks : Nat → Option Nat) : List Tree → Prop
    | [] => True
    | t :: ts => alphabetTree ranks t ∧ alphabetForest ranks ts
end

private theorem skeletonForest_length (bs : List Body) :
    (skeletonForest bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [skeletonForest,ih]

mutual
  theorem readBody_local (ranks : Nat → Option Nat) (args : BoundArgs)
      (hv : ∀ a ∈ args, localValid ranks a.2) :
      ∀ (s : Tree) (b : Body), alphabetTree ranks s → readBody args s = some b →
        localValidBody ranks b
    | .node f ts,b,hr,h => by
      by_cases hf : f % 2 = 0
      · cases ho : readBodyForest args ts with
        | none => simp [readBody,hf,ho] at h
        | some bs =>
          have he : Body.term (f/2) bs = b := by simpa [readBody,hf,ho] using h
          subst b
          obtain ⟨hs,hl⟩ : ranks (f/2) = some ts.length ∧ alphabetForest ranks ts := by
            simpa [alphabetTree,hf] using hr
          have hlen : bs.length = ts.length := by
            have eq := (readBodyForest_sound args ts bs ho).1
            -- Both skeleton computation and body reading keep the child list length.
            exact (skeletonForest_length bs).symm.trans (congrArg List.length eq)
          exact ⟨by simpa [hlen] using hs,readBodyForest_local ranks args hv ts bs hl ho⟩
      · have he : ts = [] := by simpa [alphabetTree,hf] using hr
        subst ts
        cases hl : lookup args Prod.fst (f/2) with
        | none => simp [readBody,hf,hl] at h
        | some a =>
          have e : Body.slot a.1 a.2 = b := by simpa [readBody,hf,hl] using h
          subst b
          exact hv a (lookup_mem_key args _ _ hl).1
  theorem readBodyForest_local (ranks : Nat → Option Nat) (args : BoundArgs)
      (hv : ∀ a ∈ args, localValid ranks a.2) :
      ∀ (ss : List Tree) (bs : List Body), alphabetForest ranks ss →
        readBodyForest args ss = some bs → localValidBodyForest ranks bs
    | [],bs,_,h => by
      have e : [] = bs := Option.some.inj h
      subst bs
      exact True.intro
    | s::ss,bs,hr,h => by
      cases ho : readBody args s with
      | none => simp [readBodyForest,ho] at h
      | some b =>
        cases hp : readBodyForest args ss with
        | none => simp [readBodyForest,ho,hp] at h
        | some us =>
          have he : b::us = bs := by simpa [readBodyForest,ho,hp] using h
          subst bs
          exact ⟨readBody_local ranks args hv s b hr.1 ho,
            readBodyForest_local ranks args hv ss us hr.2 hp⟩
end

end P11.GroundTrees.MarkerDecoder
