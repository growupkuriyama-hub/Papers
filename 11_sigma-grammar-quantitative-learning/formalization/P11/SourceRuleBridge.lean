import P11.SourceNormalization

namespace P11.GroundTrees.MarkerDecoder

mutual
  theorem operandsArgs_all (P : Operand → Prop) :
      ∀ b : Body, (∀ jt ∈ arguments b, ∀ x ∈ operands jt.2, P x) →
        ∀ x ∈ operandsArgs b, P x
    | .slot j t,h,x,hx => h (j,t) List.mem_cons_self x hx
    | .term _ bs,h,x,hx => operandsArgsForest_all P bs h x hx
  theorem operandsArgsForest_all (P : Operand → Prop) :
      ∀ bs : List Body, (∀ jt ∈ argumentsForest bs, ∀ x ∈ operands jt.2, P x) →
        ∀ x ∈ operandsArgsForest bs, P x
    | [],_,_,hx => by simp [operandsArgsForest] at hx
    | b::bs,h,x,hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact operandsArgs_all P b (fun jt hj => h jt (List.mem_append_left _ hj)) x hx
      · exact operandsArgsForest_all P bs (fun jt hj => h jt (List.mem_append_right _ hj)) x hx
end

mutual
  theorem inline_uses_env (env : Nat → Option Tree) :
      ∀ (o : Outer) (t : Template), inlineOuter env o = some t →
        ∀ x ∈ operands t, env x.index = some x.tree
    | .param j,t,h => by
      have he : Template.param j = t := Option.some.inj h
      subst t
      simp [operands]
    | .term f os,t,h => by
      cases ho : inlineForest env os with
      | none => simp [inlineOuter,ho] at h
      | some ts =>
        have he : Template.term f ts = t := by simpa [inlineOuter,ho] using h
        subst t
        exact inlineForest_uses_env env os ts ho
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
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact he.symm ▸ hs
            · refine operandsArgs_all (fun a => env a.index = some a.tree) b ?_ x hx
              intro jt hmem a ham
              rw [hj] at hmem
              obtain ⟨j,_,hlookup⟩ := List.mem_filterMap.mp hmem
              exact inlineArgs_uses_env env os as ha jt (lookup_mem_key _ _ _ hlookup).1 a ham
  theorem inlineForest_uses_env (env : Nat → Option Tree) :
      ∀ (os : List Outer) (ts : List Template), inlineForest env os = some ts →
        ∀ x ∈ operandsForest ts, env x.index = some x.tree
    | [],ts,h => by
      have he : [] = ts := Option.some.inj h
      subst ts
      simp [operandsForest]
    | o::os,ts,h => by
      cases ho : inlineOuter env o with
      | none => simp [inlineForest,ho] at h
      | some t =>
        cases ht : inlineForest env os with
        | none => simp [inlineForest,ho,ht] at h
        | some us =>
          have he : t::us = ts := by simpa [inlineForest,ho,ht] using h
          subst ts
          intro x hx
          exact (List.mem_append.mp hx).elim (inline_uses_env env o t ho x)
            (inlineForest_uses_env env os us ht x)
  theorem inlineArgs_uses_env (env : Nat → Option Tree) :
      ∀ (os : List (Nat × Outer)) (as : BoundArgs), inlineArgs env os = some as →
        ∀ jt ∈ as, ∀ x ∈ operands jt.2, env x.index = some x.tree
    | [],as,h => by
      have he : [] = as := Option.some.inj h
      subst as
      simp
    | (j,o)::os,as,h => by
      cases ho : inlineOuter env o with
      | none => simp [inlineArgs,ho] at h
      | some t =>
        cases ht : inlineArgs env os with
        | none => simp [inlineArgs,ho,ht] at h
        | some us =>
          have he : (j,t)::us = as := by simpa [inlineArgs,ho,ht] using h
          subst as
          intro jt hj x hx
          rcases List.mem_cons.mp hj with rfl | hj
          · exact inline_uses_env env o t ho x hx
          · exact inlineArgs_uses_env env os us ht jt hj x hx
end

universe u
variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}

namespace RankedOp

/-- Same ordinary source operation and operand tuple, comparing call
    argument maps in numeric slot order rather than traversal order. -/
def matchNormalized {f : RankedOp h} (p : f.Presentation)
    (xs : (i : Fin f.arity) → RankValue (f.arg i).val) (t : Template) : Bool :=
  decide (normalOuter (detach t) = normalOuter p.outer) &&
    (List.finRange f.arity).all (fun i => decide (operandEnv t i.val = some (xs i).val))

def searchNormalized {f : RankedOp h} (ranks : Nat → Option Nat) (p : f.Presentation)
    (xs : (i : Fin f.arity) → RankValue (f.arg i).val) : List Template :=
  (recoveredTemplates ranks f.profile f.out.val (f.eval xs).val).filter (matchNormalized p xs)

theorem searchNormalized_spec {f : RankedOp h} (ranks : Nat → Option Nat) (p : f.Presentation)
    (xs : (i : Fin f.arity) → RankValue (f.arg i).val) (t : Template) :
    t ∈ searchNormalized ranks p xs ↔
      (expand t = (f.eval xs).val ∧ valid ranks f.profile f.out.val t = true) ∧
      normalOuter (detach t) = normalOuter p.outer ∧
      ∀ i : Fin f.arity, operandEnv t i.val = some (xs i).val := by
  simp [searchNormalized,matchNormalized,recoveredTemplates_exact,List.all_eq_true]

/-- A registered grammar operation needs only independent ranked source
    conditions, not a supplied inlining or a guessed marker decoration. -/
theorem source_application_recovered {f : RankedOp h} (ranks : Nat → Option Nat)
    (p : f.Presentation) (xs : (i : Fin f.arity) → RankValue (f.arg i).val)
    (hr : SourceReady ranks (f.inputEnv xs) p.outer)
    (hc : (sourceInfo p.outer).calls.Perm (expectedProfile f.profile))
    (hp : (sourceInfo p.outer).params.Perm (List.range f.out.val)) :
    ∃ t, inlineOuter (f.inputEnv xs) p.outer = some t ∧ t ∈ searchNormalized ranks p xs := by
  obtain ⟨t,he,hev,hrec⟩ := compile_source ranks (f.inputEnv xs) f.profile f.out.val p.outer hr hc hp
  have hvalid := (recoveredTemplates_sound hrec).2
  have htree : expand t = (f.eval xs).val := Option.some.inj (hev.symm.trans (p.correct xs))
  refine ⟨t,he,(searchNormalized_spec ranks p xs t).mpr
    ⟨⟨htree,hvalid⟩,inline_normal ranks _ _ _ hr he,?_⟩⟩
  intro i
  have hi : i.val < f.profile.length := by simp
  obtain ⟨a,ha,hai,_,hl⟩ := lookup_operand ranks f.profile f.out.val t hvalid ⟨i.val,hi⟩
  have hinput := inline_uses_env (f.inputEnv xs) _ _ he a ha
  rw [hai,inputEnv,dif_pos i.isLt] at hinput
  have hlookup : lookup (operands t) Operand.index i.val = some a := hl
  simp only [operandEnv,hlookup,Option.map]
  exact hinput.symm

end RankedOp
end P11.GroundTrees.MarkerDecoder
