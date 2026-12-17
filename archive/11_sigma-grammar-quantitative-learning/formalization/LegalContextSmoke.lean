import P11.FlattenUnary

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ranks (n : Nat) : Option Nat :=
  if n < 2 then some 0 else if n = 2 then some 2 else none

private local instance (t : Tree) : Decidable (alphabetTree ranks t) := alphabetDecision ranks t

private def a : LegalValue ranks 0 := ⟨⟨.node 0 [],by decide⟩,by decide⟩
private def b : LegalValue ranks 0 := ⟨⟨.node 2 [],by decide⟩,by decide⟩
private def left : LegalValue ranks 1 := ⟨⟨.node 4 [parameter 0,b.val.val],by decide⟩,by decide⟩
private def right : LegalValue ranks 1 := ⟨⟨.node 4 [a.val.val,parameter 0],by decide⟩,by decide⟩
private def wrongLeft : LegalValue ranks 1 := ⟨⟨.node 4 [b.val.val,parameter 0],by decide⟩,by decide⟩
private def wrongArity : RankValue 0 := ⟨.node 0 [.node 0 []],by decide⟩

private def source : LegalUnarySource (k := 1) (i := 1) (out := 0) ranks
    (fun x => legalPlugOne x a) where
  outer := .call 0 [(0,.term 0 [])]
  ready := by
    intro x
    change _ ∧ _ ∧ ∃ t, unaryInput x.val 0 = some t ∧ _ ∧ _
    exact ⟨List.Perm.refl _,⟨⟨rfl,trivial⟩,trivial⟩,
      x.val.val,rfl,x.val.property,x.property⟩
  oneCall := List.Perm.refl _
  params := List.Perm.refl _
  agrees := by
    intro x
    change instantiate (fun j => (lookup [(0,a.val.val)] Prod.fst j).map Prod.snd) x.val.val =
      some (plugOne x.val a.val).val
    have he : (fun j => (lookup [(0,a.val.val)] Prod.fst j).map Prod.snd) = oneEnv a.val := by
      funext j
      by_cases hj : j = 0 <;> simp [lookup,oneEnv,hj,eq_comm]
    rw [he]
    exact plugOne_spec _ _

example : (legalPlugOne left a).val.val = .node 4 [a.val.val,b.val.val] := by native_decide
example : (legalPlugOne right a).val.val = .node 4 [a.val.val,a.val.val] := by native_decide
example :
    ∃ t ∈ recoveredTemplates ranks [1] 0 (legalPlugOne left a).val.val,
      normalOuter (detach t) = normalOuter source.outer := source.recover left
example :
    ∃ t ∈ recoveredTemplates ranks [1] 0 (legalPlugOne right a).val.val,
      normalOuter (detach t) = normalOuter source.outer := source.recover right
example : left ∈ legalChoices (by decide : 1 ≤ 1) (legalPlugOne left a) := by native_decide
example : wrongLeft ∉ legalChoices (by decide : 1 ≤ 1) (legalPlugOne left a) := by native_decide
example : ¬ alphabetTree ranks wrongArity.val := by decide
example : ¬ SourceReady ranks (unaryInput wrongArity) (.call 0 []) :=
  call_requires_legal wrongArity [] (by decide)

open P11

private def TB (_ : Fin 2) : Type := Unit
private def typing (i : Fin 2) (_ : LegalValue ranks i.val) : TB i := ()
private def N (_ : Fin 2) : Type := Unit
private instance (i : Fin 2) : DecidableEq (N i) := inferInstanceAs (DecidableEq Unit)
private def cst (i : Fin 2) (x : LegalValue ranks i.val) : LegalOp ranks typing :=
  ⟨0,Fin.elim0,i,fun _ => x,fun _ => (),fun _ => rfl⟩
private def plug : LegalOp ranks typing where
  arity := 2
  arg := fun j => if j.val = 0 then 1 else 0
  out := 0
  eval x := legalPlugOne (x 0) (x 1)
  evalType _ := ()
  preserves _ := rfl

private def aRule : Rule typing N := ⟨cst 0 a,(),Fin.elim0⟩
private def lRule : Rule typing N := ⟨cst 1 left,(),Fin.elim0⟩
private def pRule : Rule typing N := ⟨plug,(),fun _ => ()⟩
private def G : Grammar typing N 0 := ⟨{r | r = aRule ∨ r = lRule ∨ r = pRule},{()}⟩

private def finite : G.FinitePresentation where
  sorts := List.finRange 2
  allSorts := List.mem_finRange
  nts := fun _ => [()]
  allNts := by intro i x; cases x; simp
  rules := [⟨aRule,Or.inl rfl⟩,⟨lRule,Or.inr (Or.inl rfl)⟩,⟨pRule,Or.inr (Or.inr rfl)⟩]
  allRules := by rintro ⟨r,hr⟩; rcases hr with rfl | rfl | rfl <;> simp
  starts := [⟨(),rfl⟩]
  allStarts := by rintro ⟨x,_⟩; cases x; simp

private def argCode : Outer := .call 0 [(0,.call 1 [])]
private def ruleOuter (r : Rule typing N) : Outer :=
  if r.op.arity = 2 then argCode else
  if r.op.out.val = 0 then .term 0 [] else .term 2 [.param 0,.term 1 []]

private def ruleSource (r : Rule typing N) (hr : r ∈ G.rules) : LegalOp.Source r.op where
  outer := ruleOuter r
  shape := by
    rcases hr with rfl | rfl | rfl
    · exact ⟨rfl,trivial⟩
    · exact ⟨rfl,trivial,⟨rfl,trivial⟩,trivial⟩
    · exact ⟨rfl,List.Perm.refl _,⟨rfl,List.Perm.refl _,trivial⟩,trivial⟩
  calls := by rcases hr with rfl | rfl | rfl <;> exact List.Perm.refl _
  params := by rcases hr with rfl | rfl | rfl <;> exact List.Perm.refl _
  correct := by
    rcases hr with rfl | rfl | rfl
    · intro xs; rfl
    · intro xs; rfl
    · intro xs
      have hground : instantiate (fun j => (lookup ([] : List (Nat × Tree)) Prod.fst j).map Prod.snd)
          (xs (⟨1,by decide⟩ : Fin 2)).val.val = some (xs (⟨1,by decide⟩ : Fin 2)).val.val :=
        ground_identity _ _ (rank_zero_labels (xs (⟨1,by decide⟩ : Fin 2)).val)
      simp only [ruleOuter,pRule,plug,if_true,argCode,evalDetached,evalDetachedArgs,LegalOp.input,
        legalPlugOne,dif_pos (by decide : 0 < 2),dif_pos (by decide : 1 < 2),Option.bind_some]
      dsimp only [Bind.bind, Option.bind]
      rw [hground]
      dsimp only [Pure.pure, Option.pure_def]
      change instantiate (fun j => (lookup [(0,(xs (1 : Fin 2)).val.val)] Prod.fst j).map Prod.snd)
        (xs (0 : Fin 2)).val.val = some (plugOne (xs (0 : Fin 2)).val (xs (1 : Fin 2)).val).val
      have he : (fun j => (lookup [(0,(xs (1 : Fin 2)).val.val)] Prod.fst j).map Prod.snd) =
          oneEnv (xs (1 : Fin 2)).val := by
        funext j
        by_cases hj : j = 0 <;> simp [lookup,oneEnv,hj,eq_comm]
      rw [he]
      exact plugOne_spec _ _

example : (finite.compile (legalChartCover ruleSource a)).run = true := by native_decide
example : (finite.compile (legalChartCover ruleSource (legalPlugOne left a))).run = true := by native_decide
example : (finite.compile (legalChartCover ruleSource (legalPlugOne left (legalPlugOne left a)))).run = true := by native_decide
example : (finite.compile (legalChartCover ruleSource (legalPlugOne right a))).run = false := by native_decide
example : (finite.compile (legalChartCover ruleSource b)).run = false := by native_decide

private def ops : Set (LegalOp ranks typing) := {f | f = cst 1 left ∨ f = plug}

private def scopedSource (f : LegalOp ranks typing) (hf : f ∈ ops) : LegalOp.Source f := by
  let r : Rule typing N := ⟨f,(),fun _ => ()⟩
  have hr : r ∈ G.rules := by
    rcases hf with hf | hf
    · exact Or.inr (Or.inl (by subst f; rfl))
    · exact Or.inr (Or.inr (by subst f; rfl))
  exact ruleSource r hr

private def held (j : Fin 2) (h : j ≠ (1 : Fin 2)) : LegalValue ranks (plug.arg j).val := by
  have e : j = (0 : Fin 2) := by
    have hj := j.isLt
    by_contra hn
    have h' : j.val ≠ 0 := fun h0 => hn (Fin.ext h0)
    exact h (Fin.ext (by change j.val = 1; omega))
  exact e.symm ▸ left

private theorem held_generated (j : Fin 2) (h : j ≠ (1 : Fin 2)) : Generated ops (plug.arg j) (held j h) := by
  have e : j = (0 : Fin 2) := by
    have hj := j.isLt
    by_contra hn
    have h' : j.val ≠ 0 := fun h0 => hn (Fin.ext h0)
    exact h (Fin.ext (by change j.val = 1; omega))
  subst j
  exact Generated.step (cst 1 left) (Or.inl rfl) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

private def layer (d : LegalValue ranks 0 → LegalValue ranks 0) (x : LegalValue ranks 0) :
    LegalValue ranks 0 := plug.eval (splice (1 : Fin 2) held (d x))

private theorem layer_context (d : LegalValue ranks 0 → LegalValue ranks 0)
    (hd : LinearContext ops 0 0 d) : LinearContext ops 0 0 (layer d) :=
  .step plug (Or.inr rfl) (1 : Fin 2) held held_generated hd

private theorem twoLayers : LinearContext ops 0 0 (layer (layer id)) :=
  layer_context _ (layer_context _ (.hole 0))

example : Nonempty (LegalUnarySource (k := 1) (i := 0) (out := 0) ranks (layer (layer id))) :=
  linear_flatten_unary scopedSource twoLayers a

example : ∃ p : LegalUnarySource (k := 1) (i := 0) (out := 0) ranks (layer (layer id)),
    ∃ t ∈ recoveredTemplates ranks [0] 0 (layer (layer id) b).val.val,
      normalOuter (detach t) = normalOuter p.outer :=
  linear_context_recovered scopedSource twoLayers b
