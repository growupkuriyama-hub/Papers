import P11.RankedPlug
import P11.SourceRuleBridge
import P11.RankedRuleSearch

open P11 P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def B (_ : Fin 2) : Type := Unit
private def h (i : Fin 2) (_ : RankValue i.val) : B i := ()
private def N (_ : Fin 2) : Type := Unit
private def zeroValue : RankValue 0 := ⟨.node 0 [],by decide⟩
private def identityValue : RankValue 1 := ⟨parameter 0,by decide⟩

private def applyOp : RankedOp (k := 1) h where
  arity := 2
  arg := fun i => if i.val = 0 then 1 else 0
  out := 0
  eval := fun xs => plugOne (xs 0) (xs 1)
  evalType := fun _ => ()
  preserves := fun _ => rfl

private def code : RankedOp.Presentation applyOp where
  outer := .call 0 [(0,.call 1 [])]
  correct := by
    intro xs
    have e :
        (fun j => (lookup [(0,(xs (1 : Fin 2)).val)] Prod.fst j).map Prod.snd) =
          oneEnv (xs (1 : Fin 2)) := by
      funext j
      by_cases hj : j = 0
      · subst j
        rfl
      · simp [lookup,oneEnv,hj,Ne.symm hj]
    have he : evalDetached (RankedOp.inputEnv applyOp xs) (.call 1 []) =
        some (xs (1 : Fin 2)).val := by
      -- A rank-zero operand has no holes; identity substitution is proved below.
      simp [evalDetached,RankedOp.inputEnv,applyOp,evalDetachedArgs]
      exact ground_identity _ _ (rank_zero_labels (xs (1 : Fin 2)))
    rw [evalDetached,evalDetachedArgs,he]
    simp only [RankedOp.inputEnv,dif_pos (by decide : 0 < applyOp.arity),
      Option.bind_some,evalDetachedArgs]
    change instantiate _ (xs (0 : Fin 2)).val = some (plugOne (xs (0 : Fin 2)) (xs (1 : Fin 2))).val
    rw [e]
    exact plugOne_spec _ _

private def constantOp (i : Fin 2) (x : RankValue i.val) : RankedOp (k := 1) h :=
  ⟨0,Fin.elim0,i,fun _ => x,fun _ => (),fun _ => rfl⟩
private def applyRule : Rule h N := ⟨applyOp, (), fun _ => ()⟩
private def leafRule : Rule h N := ⟨constantOp 0 zeroValue, (), Fin.elim0⟩
private def idRule : Rule h N := ⟨constantOp 1 identityValue, (), Fin.elim0⟩
private def G : Grammar h N 0 :=
  ⟨{r | r = applyRule ∨ r = leafRule ∨ r = idRule}, {()}⟩

private def xs (i : Fin applyOp.arity) : RankValue (applyOp.arg i).val :=
  if hi : i.val = 0 then by simpa [applyOp,hi] using identityValue
  else by simpa [applyOp,hi] using zeroValue

private def ranks (f : Nat) : Option Nat := if f = 0 then some 0 else none
private def t : Template := .call 0 (.slot 0 (.call 1 (.term 0 [])))

private theorem encodes : RankedOp.Encodes applyOp ranks code xs t where
  wellRanked := by decide
  outer_eq := rfl
  inputs := by
    intro i
    have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
      have il := i.isLt
      by_cases e : i.val = 0
      · exact Or.inl (Fin.ext e)
      · right
        apply Fin.ext
        change i.val = 1
        change i.val < 2 at il
        omega
    rcases hi with rfl | rfl <;> decide

example : t ∈ recoveredTemplates ranks (RankedOp.profile applyOp) 0 (applyOp.eval xs).val :=
  RankedOp.encodes_recovered encodes

example : G.Derives 0 () zeroValue := by
  have h : G.Derives _ applyRule.lhs
      (⟨expand t,result_rank encodes.wellRanked⟩ : RankValue applyOp.out.val) := by
    apply derives_of_marker (G := G) (r := applyRule) (Or.inl rfl) encodes
    intro i
    have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
      have il := i.isLt
      by_cases e : i.val = 0
      · exact Or.inl (Fin.ext e)
      · right
        apply Fin.ext
        change i.val = 1
        change i.val < 2 at il
        omega
    rcases hi with rfl | rfl
    · exact Grammar.Derives.step (G := G) idRule (Or.inr (Or.inr rfl)) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    · exact Grammar.Derives.step (G := G) leafRule (Or.inr (Or.inl rfl)) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact h

example : (applyOp.eval xs).val = zeroValue.val := by decide

example : t ∈ RankedOp.searchApplication ranks code xs :=
  (RankedOp.searchApplication_spec ranks code xs t).mpr encodes

example : (RankedOp.searchApplication ranks code xs).length = 1 := by native_decide

example : decide (Outer.call 0 [(0,.param 0),(1,.param 1)] =
    Outer.call 0 [(1,.param 1),(0,.param 0)]) = false := by decide

example : (plugOne (⟨.node 2 [parameter 0],by decide⟩ : RankValue 1) zeroValue).val =
    .node 2 [.node 0 []] := by decide

private theorem apply_source_ready :
    SourceReady ranks (RankedOp.inputEnv applyOp xs) code.outer := by
  change ([(0,Outer.call 1 [])].map Prod.fst).Perm (List.range 1) ∧
    SourceArgsReady ranks (RankedOp.inputEnv applyOp xs) [(0,Outer.call 1 [])] ∧
    ∃ s, RankedOp.inputEnv applyOp xs 0 = some s ∧ hasRank 1 s = true ∧ alphabetTree ranks s
  refine ⟨by decide, ?_, parameter 0, by decide, by decide, by simp [alphabetTree,parameter]⟩
  refine ⟨?_,True.intro⟩
  refine ⟨by decide,True.intro,.node 0 [],by decide,by decide,?_⟩
  simp [alphabetTree,alphabetForest,ranks]

example : ∃ t, inlineOuter (RankedOp.inputEnv applyOp xs) code.outer = some t ∧
    t ∈ RankedOp.searchNormalized ranks code xs :=
  RankedOp.source_application_recovered ranks code xs apply_source_ready (by decide) (by decide)
