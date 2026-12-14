import P13.SparseCountedGrammar

/-! In the assembled finite sparse grammar, an auxiliary child can
derive exactly its intended spelling and can replay every chosen
subprogram occurrence of its literal block. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

theorem castRule_eval_back {r d e : ℕ} {ar br : Fin r→ℕ} (h : d=e) (hc : ar=br)
    (p : Rule A d ar) (xs : ∀ j, Tuple A (br j)) :
    (castRule h hc p).eval xs =
      castTuple h (p.eval (fun j => castTuple (congrFun hc.symm j) (xs j))) := by
  subst e
  subst br
  rfl

theorem literalShape_word (q : OldRule G) (j : BlockId G q) (a : A)
    (h : BlockProgram.literal a∈(program G q j).subprograms)
    (xs : ∀ i : Fin 0, Tuple A (fan G (Fin.elim0 i))) :
    ((literalShape G q j a h).template.eval xs (0 : Fin 1)).val=FreeMonoid.of a := by
  change ((castRule rfl _ (BlockProgram.rule (.literal a)).template).eval xs (0 : Fin 1)).val=_
  rw [castRule_eval_back]
  change FreeMonoid.of a*1=FreeMonoid.of a
  exact mul_one _

theorem concatShape_word (q : OldRule G) (j : BlockId G q) (l r : BlockProgram A)
    (h : BlockProgram.concat l r∈(program G q j).subprograms)
    (xs : ∀ i : Fin 2, Tuple A (fan G (concatChildren G q j l r h i))) :
    ((concatShape G q j l r h).template.eval xs (0 : Fin 1)).val=
      (xs (0 : Fin 2) (0 : Fin 1)).val*(xs (1 : Fin 2) (0 : Fin 1)).val := by
  change ((castRule rfl (concat_arity G q j l r h).symm (BlockProgram.rule (.concat l r)).template).eval
    xs (0 : Fin 1)).val=_
  rw [castRule_eval_back]
  change ((xs (0 : Fin 2) (0 : Fin 1)).val*((xs (1 : Fin 2) (0 : Fin 1)).val*1))=_
  rw [mul_one]

noncomputable def auxTree (q : OldRule G) (j : BlockId G q) :
    ∀ (b : BlockProgram A) (h : b∈(program G q j).subprograms),
      Tree (counted G).grammar (.inr ⟨q,j,⟨b,h⟩⟩)
  | .literal a,h => .node (literalShape G q j a h) (auxiliary_legal G _) (fun i => Fin.elim0 i)
  | .concat l r,h =>
    let hc := BlockProgram.subprograms_exact.mp h
    let hl := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.left (.self l)).trans hc)
    let hr := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.right (.self r)).trans hc)
    .node (concatShape G q j l r h) (auxiliary_legal G _)
      (Fin.cases (motive:=fun i => Tree (counted G).grammar (concatChildren G q j l r h i))
        (auxTree q j l hl) (fun _ => auxTree q j r hr))

theorem auxTree_yield (q : OldRule G) (j : BlockId G q) (b : BlockProgram A)
    (h : b∈(program G q j).subprograms) :
    ((auxTree G q j b h).eval (0 : Fin 1)).val=b.spelling := by
  induction b with
  | literal a => exact literalShape_word G q j a h _
  | concat l r il ir =>
    unfold auxTree
    rw [Tree.eval,concatShape_word]
    change ((auxTree G q j l _).eval (0 : Fin 1)).val *
      ((auxTree G q j r _).eval (0 : Fin 1)).val=l.spelling*r.spelling
    rw [il,ir]

theorem aux_root (q : OldRule G) (j : BlockId G q) :
    ∃ t : Tree (counted G).grammar (.inr (freshChild G q j)),
      (t.eval (0 : Fin 1)).val=(blockWord G q j).val :=
  ⟨auxTree G q j _ _,(auxTree_yield G q j _ _).trans (BlockProgram.make_exact _)⟩

end P13.MCFG.SparseConversion
