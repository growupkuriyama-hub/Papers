import P13.SparseOldReplay
import P13.SparseCountedBounds

/-! A mark in the true source parse persists in its sparse lift, and
every auxiliary mark belonging to that source rule is present in the
same lifted parse. Thus marked thickness cannot increase. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

theorem auxTree_marked (q : OldRule G) (j : BlockId G q) {p b : BlockProgram A}
    (h : BlockProgram.Contains p b) (hp : p∈(program G q j).subprograms)
    (hb : b∈(program G q j).subprograms) :
    Uses (auxiliary G ⟨q,j,⟨p,hp⟩⟩) (auxTree G q j b hb) := by
  induction h with
  | self =>
    cases p <;> simp only [auxTree,auxiliary] <;> exact Uses.root _ _
  | @left l r _ ih =>
    let hc := BlockProgram.subprograms_exact.mp hb
    let hl := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.left (.self l)).trans hc)
    let hr := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.right (.self r)).trans hc)
    let kids := Fin.cases (motive:=fun i => Tree (counted G).grammar (concatChildren G q j l r hb i))
      (auxTree G q j l hl) (fun _ => auxTree G q j r hr)
    exact @Uses.down A (Label G) (counted G).grammar (.inr ⟨q,j,⟨p,hp⟩⟩)
      (auxiliary G ⟨q,j,⟨p,hp⟩⟩) (.inr ⟨q,j,⟨.concat l r,hb⟩⟩) (concatShape G q j l r hb)
      (auxiliary_legal G _) kids (0 : Fin 2) (ih hl)
  | @right l r _ ih =>
    let hc := BlockProgram.subprograms_exact.mp hb
    let hl := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.left (.self l)).trans hc)
    let hr := BlockProgram.subprograms_exact.mpr ((BlockProgram.Contains.right (.self r)).trans hc)
    let kids := Fin.cases (motive:=fun i => Tree (counted G).grammar (concatChildren G q j l r hb i))
      (auxTree G q j l hl) (fun _ => auxTree G q j r hr)
    exact @Uses.down A (Label G) (counted G).grammar (.inr ⟨q,j,⟨p,hp⟩⟩)
      (auxiliary G ⟨q,j,⟨p,hp⟩⟩) (.inr ⟨q,j,⟨.concat l r,hb⟩⟩) (concatShape G q j l r hb)
      (auxiliary_legal G _) kids (1 : Fin 2) (ih hr)

theorem uses_cast {X Y Z : Label G} (p : Shape A (Label G) (fan G) X) (h : Y=Z)
    (t : Tree (counted G).grammar Y) (ht : Uses p t) : Uses p (castLabel G h t) := by
  subst Z
  exact ht

theorem lift_occurrence {X Y : N} {p : Shape A N G.grammar.fan X} {t : Tree G.grammar Y}
    (h : Uses p t) {Z : Label G} (q : Shape A (Label G) (fan G) Z)
    (atRoot : ∀ hp (kids : ∀ i, Tree G.grammar (p.child i)), Uses q (liftTree G (.node p hp kids))) :
    Uses q (liftTree G t) := by
  induction h with
  | root hp kids => exact atRoot hp kids
  | @down Y u hu kids i sub ih =>
    let U : OldRule G := ⟨⟨Y,u⟩,(G.exactRules _).mpr hu⟩
    let vKids := attachTrees G U (fun j => liftTree G (kids j)) (canonicalBlock G U)
    have hSub : Uses q (vKids (Fin.castAdd (lettersList u.template).length i)) := by
      unfold vKids attachTrees
      rw [Fin.addCases_left]
      exact uses_cast G q _ _ ih
    exact @Uses.down A (Label G) (counted G).grammar Z q (.inl Y)
      (lifted G U) (lifted_legal G U) vKids (Fin.castAdd _ i) hSub

theorem lift_marks_old (q : OldRule G) {X : N} {t : Tree G.grammar X}
    (h : Uses q.val.2 t) : Uses (lifted G q) (liftTree G t) := by
  apply lift_occurrence G h
  intro hR kids
  exact Uses.root _ _

theorem lift_marks_aux (a : Aux G) {X : N} {t : Tree G.grammar X}
    (h : Uses a.1.val.2 t) : Uses (auxiliary G a) (liftTree G t) := by
  rcases a with ⟨q,j,⟨p,hp⟩⟩
  apply lift_occurrence G h
  intro hR kids
  let vKids := attachTrees G q (fun i => liftTree G (kids i)) (canonicalBlock G q)
  have hB : Uses (auxiliary G ⟨q,j,⟨p,hp⟩⟩) (vKids (Fin.natAdd q.val.2.rank j)) := by
    unfold vKids attachTrees
    rw [Fin.addCases_right]
    apply uses_cast
    exact auxTree_marked G q j (BlockProgram.subprograms_exact.mp hp) hp _
  exact @Uses.down A (Label G) (counted G).grammar (.inr ⟨q,j,⟨p,hp⟩⟩)
    (auxiliary G ⟨q,j,⟨p,hp⟩⟩) (.inl q.val.1) (lifted G q) (lifted_legal G q)
    vKids (Fin.natAdd q.val.2.rank j) hB

theorem liftTree_weight {X : N} (t : Tree G.grammar X) : (liftTree G t).weight=t.weight := by
  change TupleContext.totalLength (liftTree G t).eval=TupleContext.totalLength t.eval
  rw [liftTree_eval]

theorem sparse_thickness {T : ℕ} (h : ThicknessLE G.grammar G.start T) :
    ThicknessLE (counted G).grammar (counted G).start T := by
  intro X p hp
  let witness := fun r : RuleId (counted G).grammar =>
    ∃ t : Tree (counted G).grammar (counted G).start, Uses r.2 t ∧ t.weight≤T
  rcases new_rules G p hp with ⟨q,he⟩|⟨a,he⟩
  · obtain ⟨t,hU,hT⟩ := h q.val.1 q.val.2 ((G.exactRules _).mp q.property)
    exact Eq.mp (congrArg witness he) ⟨liftTree G t,lift_marks_old G q hU,(liftTree_weight G t).trans_le hT⟩
  · obtain ⟨t,hU,hT⟩ := h a.1.val.1 a.1.val.2 ((G.exactRules _).mp a.1.property)
    exact Eq.mp (congrArg witness he) ⟨liftTree G t,lift_marks_aux G a hU,(liftTree_weight G t).trans_le hT⟩

end P13.MCFG.SparseConversion
