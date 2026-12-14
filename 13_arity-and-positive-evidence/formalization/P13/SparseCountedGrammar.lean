import P13.SparseAuxiliaryIndex
import P13.SparseRuleAdjacency
import P13.NativeReducedReplay

/-! The finite sparse grammar. Its new labels are each attached to
one old counted rule and one literal block occurrence. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

noncomputable def liftedChild (q : OldRule G) :
    Fin (q.val.2.rank+(lettersList q.val.2.template).length)→Label G :=
  Fin.addCases (fun j => .inl (q.val.2.child j)) (fun j => .inr (freshChild G q j))

theorem lifted_arity (q : OldRule G) :
    (fun i => fan G (liftedChild G q i)) =
      augmented (fun j => G.grammar.fan (q.val.2.child j)) (lettersList q.val.2.template).length := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [liftedChild,Fin.addCases_left,fan,augmented_old]
  · intro j
    simp only [liftedChild,Fin.addCases_right,fan,augmented_fresh]

noncomputable def lifted (q : OldRule G) : Shape A (Label G) (fan G) (.inl q.val.1) where
  rank := q.val.2.rank+(lettersList q.val.2.template).length
  child := liftedChild G q
  template := castRule rfl (lifted_arity G q).symm (expanded q.val.2.template)

theorem lifted_good (hG : G.grammar.Good) (q : OldRule G) :
    (lifted G q).template.Ordered ∧ (lifted G q).template.NonAdjacent := by
  have hg := hG q.val.1 q.val.2 ((G.exactRules _).mp q.property)
  exact castRule_good _ _ _ ⟨expanded_ordered _ hg.1,expanded_nonAdjacent _ hg.2⟩

theorem lifted_sparse (q : OldRule G) : SparseRule (lifted G q).template :=
  castRule_sparse _ _ (.inl (sparseBody_no_letters q.val.2.template))

theorem lifted_rank (q : OldRule G) (f : ℕ) (hF : ∀ X, G.grammar.fan X≤f) :
    (lifted G q).rank≤q.val.2.rank+f*q.val.2.rank+f :=
  expanded_rank_cap q.val.2.template f (hF _) (fun _ => hF _)

noncomputable def leftLabel (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms) : Label G :=
  .inr ⟨q,j,⟨l,BlockProgram.subprograms_exact.mpr
    ((BlockProgram.Contains.left (.self l)).trans (BlockProgram.subprograms_exact.mp h))⟩⟩

noncomputable def rightLabel (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms) : Label G :=
  .inr ⟨q,j,⟨r,BlockProgram.subprograms_exact.mpr
    ((BlockProgram.Contains.right (.self r)).trans (BlockProgram.subprograms_exact.mp h))⟩⟩

noncomputable def concatChildren (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms) : Fin 2→Label G :=
  Fin.cases (leftLabel G q j l r h) (fun _ => rightLabel G q j l r h)

theorem concat_arity (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms) :
    (fun i => fan G (concatChildren G q j l r h i)) = fun _ : Fin 2 => 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

noncomputable def literalShape (q : OldRule G) (j : BlockId G q) (a : A)
    (h : BlockProgram.literal a∈(program G q j).subprograms) :
    Shape A (Label G) (fan G) (.inr ⟨q,j,⟨.literal a,h⟩⟩) where
  rank := 0
  child := Fin.elim0
  template := castRule rfl (funext fun i => Fin.elim0 i) (BlockProgram.rule (.literal a)).template

noncomputable def concatShape (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms) :
    Shape A (Label G) (fan G) (.inr ⟨q,j,⟨.concat l r,h⟩⟩) where
  rank := 2
  child := concatChildren G q j l r h
  template := castRule rfl (concat_arity G q j l r h).symm (BlockProgram.rule (.concat l r)).template

noncomputable def auxiliary : (a : Aux G)→Shape A (Label G) (fan G) (.inr a)
  | ⟨q,j,⟨.literal a,h⟩⟩ => literalShape G q j a h
  | ⟨q,j,⟨.concat l r,h⟩⟩ => concatShape G q j l r h

theorem auxiliary_good (a : Aux G) :
    (auxiliary G a).template.Ordered ∧ (auxiliary G a).template.NonAdjacent := by
  rcases a with ⟨q,j,⟨b,h⟩⟩
  cases b with
  | literal a =>
    exact castRule_good _ _ _
      (BlockProgram.grammar_good (BlockProgram.literal a) _ (BlockProgram.legal _))
  | concat l r =>
    exact castRule_good _ _ _
      (BlockProgram.grammar_good (BlockProgram.concat l r) _ (BlockProgram.legal _))

theorem auxiliary_sparse (a : Aux G) : SparseRule (auxiliary G a).template := by
  rcases a with ⟨q,j,⟨b,h⟩⟩
  cases b with
  | literal a => exact castRule_sparse _ _ (.inr ⟨rfl,rfl⟩)
  | concat l r => exact castRule_sparse _ _ (.inl ((macro_concat_form (A:=A) (.concat l r) l r).2.2.2))

theorem auxiliary_rank (a : Aux G) : (auxiliary G a).rank≤2 := by
  rcases a with ⟨q,j,⟨b,h⟩⟩
  cases b
  · exact Nat.zero_le _
  · exact le_rfl

noncomputable def table : Finset ((X : Label G) × Shape A (Label G) (fan G) X) := by
  classical
  exact (Finset.univ.image (fun q : OldRule G => ⟨.inl q.val.1,lifted G q⟩)) ∪
    Finset.univ.image (fun a : Aux G => ⟨.inr a,auxiliary G a⟩)

noncomputable def counted : CountedMCFG A (Label G) where
  grammar := ⟨fan G,fan_pos G,fun X q => (⟨X,q⟩ : _)∈table G⟩
  start := .inl G.start
  rootFan := G.rootFan
  ruleTable := table G
  exactRules := fun _ => Iff.rfl

theorem lifted_legal (q : OldRule G) : lifted G q∈(counted G).grammar.rules (.inl q.val.1) := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩

theorem auxiliary_legal (a : Aux G) : auxiliary G a∈(counted G).grammar.rules (.inr a) := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem new_rules {X : Label G} (p : Shape A (Label G) (fan G) X)
    (hp : p∈(counted G).grammar.rules X) :
    (∃ q : OldRule G, (⟨.inl q.val.1,lifted G q⟩ : RuleId (counted G).grammar)=⟨X,p⟩) ∨
    (∃ a : Aux G, (⟨.inr a,auxiliary G a⟩ : RuleId (counted G).grammar)=⟨X,p⟩) := by
  classical
  change (⟨X,p⟩ : RuleId (counted G).grammar)∈table G at hp
  simpa only [table,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] using hp

theorem sparse (X : Label G) (p : Shape A (Label G) (fan G) X)
    (hp : p∈(counted G).grammar.rules X) : SparseRule p.template := by
  rcases new_rules G p hp with ⟨q,he⟩|⟨a,he⟩
  · exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => SparseRule q.2.template) he)
      (lifted_sparse G q)
  · exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => SparseRule q.2.template) he)
      (auxiliary_sparse G a)

end P13.MCFG.SparseConversion
