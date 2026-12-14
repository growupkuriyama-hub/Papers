import P13.SparseAuxiliaryReplay

/-! Extend each original tree with the right auxiliary block trees.
No selected word or type is changed by the verified rule redirection. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

theorem lifted_old_child (q : OldRule G) (i : Fin q.val.2.rank) :
    liftedChild G q (Fin.castAdd (lettersList q.val.2.template).length i)=.inl (q.val.2.child i) :=
  Fin.addCases_left i

theorem lifted_new_child (q : OldRule G) (j : BlockId G q) :
    liftedChild G q (Fin.natAdd q.val.2.rank j)=.inr (freshChild G q j) :=
  Fin.addCases_right j

def castLabel {X Y : Label G} (h : X=Y) (t : Tree (counted G).grammar X) :
    Tree (counted G).grammar Y := Eq.ndrec (motive:=fun X => Tree (counted G).grammar X) t h

noncomputable def attachTrees (q : OldRule G)
    (xs : ∀ i, Tree (counted G).grammar (.inl (q.val.2.child i)))
    (bs : ∀ j : BlockId G q, Tree (counted G).grammar (.inr (freshChild G q j))) :
    ∀ i, Tree (counted G).grammar (liftedChild G q i) :=
  Fin.addCases (motive := fun i => Tree (counted G).grammar (liftedChild G q i))
    (fun i => castLabel G (lifted_old_child G q i).symm (xs i))
    (fun j => castLabel G (lifted_new_child G q j).symm (bs j))

theorem eval_castLabel {X Y : Label G} (h : X=Y) (t : Tree (counted G).grammar X) :
    (castLabel G h t).eval=castTuple (congrArg (fan G) h) t.eval := by
  subst Y
  rfl

theorem lifted_eval (q : OldRule G)
    (xs : ∀ i, Tree (counted G).grammar (.inl (q.val.2.child i)))
    (bs : ∀ j : BlockId G q, Tree (counted G).grammar (.inr (freshChild G q j)))
    (hs : ∀ j, (bs j).eval (0 : Fin 1)=blockWord G q j) :
    (lifted G q).template.eval (fun i => (attachTrees G q xs bs i).eval) =
      q.val.2.template.eval (fun i => (xs i).eval) := by
  change (castRule rfl (lifted_arity G q).symm (expanded q.val.2.template)).eval
    (fun i => (attachTrees G q xs bs i).eval)=_
  rw [castRule_eval_back,castTuple_rfl]
  have hMatch :
      (fun i => castTuple (congrFun (lifted_arity G q) i) (attachTrees G q xs bs i).eval) =
      augmentedInputs (fun i => (xs i).eval) (blockWord G q) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [attachTrees,Fin.addCases_left,eval_castLabel,augmentedInputs,Fin.addCases_left]
      funext k
      rfl
    · intro j
      rw [attachTrees,Fin.addCases_right,eval_castLabel,augmentedInputs,Fin.addCases_right]
      funext k
      have he : Fin.cast (congrArg (fan G) (lifted_new_child G q j).symm).symm
          (Fin.cast (congrFun (lifted_arity G q) (Fin.natAdd q.val.2.rank j)).symm k)=(0 : Fin 1) :=
        @Subsingleton.elim (Fin 1) inferInstance _ _
      change (bs j).eval _=_
      rw [he,hs]
  rw [hMatch]
  exact expanded_eval q.val.2.template _

noncomputable def canonicalBlock (q : OldRule G) (j : BlockId G q) :
    Tree (counted G).grammar (.inr (freshChild G q j)) := auxTree G q j _ _

theorem canonicalBlock_yield (q : OldRule G) (j : BlockId G q) :
    (canonicalBlock G q j).eval (0 : Fin 1)=blockWord G q j := by
  apply Subtype.ext
  exact (auxTree_yield G q j _ _).trans (BlockProgram.make_exact _)

noncomputable def liftTree : ∀ {X : N}, Tree G.grammar X→Tree (counted G).grammar (.inl X)
  | X,.node p hp xs =>
    let q : OldRule G := ⟨⟨X,p⟩,(G.exactRules _).mpr hp⟩
    .node (lifted G q) (lifted_legal G q) (attachTrees G q (fun j => liftTree (xs j)) (canonicalBlock G q))

theorem liftTree_eval {X : N} (t : Tree G.grammar X) : (liftTree G t).eval=t.eval := by
  induction t with
  | @node X p hp xs ih =>
    let q : OldRule G := ⟨⟨X,p⟩,(G.exactRules _).mpr hp⟩
    change (lifted G q).template.eval (fun i =>
      (attachTrees G q (fun j => liftTree G (xs j)) (canonicalBlock G q) i).eval)=
        p.template.eval (fun i => (xs i).eval)
    rw [lifted_eval G q _ _ (canonicalBlock_yield G q)]
    exact congrArg p.template.eval (funext ih)

theorem sparse_language_includes : G.lang⊆(counted G).lang := by
  rintro w ⟨t,rfl⟩
  refine ⟨liftTree G t,?_⟩
  rw [liftTree_eval]

end P13.MCFG.SparseConversion
