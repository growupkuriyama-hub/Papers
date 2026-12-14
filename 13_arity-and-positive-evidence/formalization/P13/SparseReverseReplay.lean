import P13.SparseOldReplay

/-! Every derivation in the finite sparse grammar has the intended
old meaning. Auxiliary labels have only their fixed program yield,
while yields at old labels can be projected to an actual old tree. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

def BackSpec (X : Label G) : Tuple A (fan G X)→Prop :=
  match X with
  | .inl X => fun u => ∃ t : Tree G.grammar X, t.eval=u
  | .inr a => fun u => (u (0 : Fin 1)).val=a.2.2.val.spelling

theorem back_cast {X Y : Label G} (h : X=Y) (t : Tree (counted G).grammar X) :
    BackSpec G X t.eval → BackSpec G Y (castLabel G h t).eval := by
  subst Y
  exact id

theorem castLabel_cancel {X Y : Label G} (h : X=Y) (t : Tree (counted G).grammar X) :
    castLabel G h.symm (castLabel G h t)=t := by
  subst Y
  rfl

noncomputable def splitOld (q : OldRule G) (kids : ∀ i, Tree (counted G).grammar (liftedChild G q i))
    (i : Fin q.val.2.rank) : Tree (counted G).grammar (.inl (q.val.2.child i)) :=
  castLabel G (lifted_old_child G q i) (kids (Fin.castAdd _ i))

noncomputable def splitNew (q : OldRule G) (kids : ∀ i, Tree (counted G).grammar (liftedChild G q i))
    (j : BlockId G q) : Tree (counted G).grammar (.inr (freshChild G q j)) :=
  castLabel G (lifted_new_child G q j) (kids (Fin.natAdd _ j))

theorem reassemble (q : OldRule G) (kids : ∀ i, Tree (counted G).grammar (liftedChild G q i)) :
    attachTrees G q (splitOld G q kids) (splitNew G q kids)=kids := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [attachTrees,Fin.addCases_left,splitOld,castLabel_cancel]
  · intro j
    rw [attachTrees,Fin.addCases_right,splitNew,castLabel_cancel]

def BackStep (r : RuleId (counted G).grammar) : Prop :=
  ∀ kids : ∀ i, Tree (counted G).grammar (r.2.child i),
    (∀ i, BackSpec G (r.2.child i) (kids i).eval) →
    BackSpec G r.1 (r.2.template.eval (fun i => (kids i).eval))

theorem back_lifted (q : OldRule G) :
    BackStep G ⟨.inl q.val.1,lifted G q⟩ := by
  classical
  intro kids ih
  let a := splitOld G q kids
  let b := splitNew G q kids
  have hA : ∀ i, ∃ t : Tree G.grammar (q.val.2.child i), t.eval=(a i).eval := fun i =>
    back_cast G (lifted_old_child G q i) _ (ih (Fin.castAdd _ i))
  choose ys hy using hA
  have hB : ∀ j, (b j).eval (0 : Fin 1)=blockWord G q j := by
    intro j
    have z := back_cast G (lifted_new_child G q j) _ (ih (Fin.natAdd _ j))
    apply Subtype.ext
    exact z.trans (BlockProgram.make_exact _)
  refine ⟨.node q.val.2 ((G.exactRules _).mp q.property) ys,?_⟩
  change q.val.2.template.eval (fun i => (ys i).eval)=
    (lifted G q).template.eval (fun i => (kids i).eval)
  rw [←reassemble G q kids,lifted_eval G q a b hB]
  exact congrArg q.val.2.template.eval (funext hy)

theorem back_auxiliary (a : Aux G) :
    BackStep G ⟨.inr a,auxiliary G a⟩ := by
  rcases a with ⟨q,j,⟨b,h⟩⟩
  cases b with
  | literal a =>
    intro kids _
    exact literalShape_word G q j a h _
  | concat l r =>
    intro kids ih
    have hL : ((kids (0 : Fin 2)).eval (0 : Fin 1)).val=l.spelling := ih (0 : Fin 2)
    have hR : ((kids (1 : Fin 2)).eval (0 : Fin 1)).val=r.spelling := ih (1 : Fin 2)
    change ((concatShape G q j l r h).template.eval (fun i => (kids i).eval) (0 : Fin 1)).val=l.spelling*r.spelling
    rw [concatShape_word,hL,hR]

theorem tree_back {X : Label G} (t : Tree (counted G).grammar X) :
    BackSpec G X t.eval := by
  induction t with
  | @node X p hp kids ih =>
    have h : BackStep G ⟨X,p⟩ := by
      rcases new_rules G p hp with ⟨q,he⟩|⟨a,he⟩
      · exact Eq.mp (congrArg (BackStep G) he) (back_lifted G q)
      · exact Eq.mp (congrArg (BackStep G) he) (back_auxiliary G a)
    exact h kids ih

theorem sparse_language_equal : (counted G).lang=G.lang := by
  apply Set.Subset.antisymm _ (sparse_language_includes G)
  rintro w ⟨t,rfl⟩
  obtain ⟨u,hu⟩ := tree_back G t
  exact ⟨u,congrArg (fun x : Tuple A (G.grammar.fan G.start) =>
    (x (Fin.cast G.rootFan.symm 0)).val) hu⟩

end P13.MCFG.SparseConversion
