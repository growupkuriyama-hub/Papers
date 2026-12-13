import P13.MCFGHeight

open P13 P13.MCFG P13.MCFG.ATree

private abbrev fan (_ : Unit) := 1

private abbrev leafShape (X : Unit) : Shape Bool Unit fan X where
  rank := 0
  child := Fin.elim0
  template := ⟨fun _ => [.inl true],by intro; simp,.refl _⟩

private abbrev unaryShape (X : Unit) : Shape Bool Unit fan X where
  rank := 1
  child := fun _ => X
  template := ⟨fun _ => [.inr ⟨0,0⟩],by intro; simp,.refl _⟩

private abbrev grammar : Grammar Bool Unit where
  fan := fan
  fan_pos := fun _ => Nat.zero_lt_succ _
  rules X := { r | r=leafShape X ∨ r=unaryShape X }

private theorem shortRow {rank d : ℕ} {arity : Fin rank → ℕ} (r : Rule Bool d arity)
    (h : ∀ i, (r.body i).length=1) : r.NonAdjacent := by
  intro i p q v w hv
  have hl := congrArg List.length hv
  rw [h i] at hl
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

private theorem grammarGood : grammar.Good := by
  intro X r hr
  change r=leafShape X ∨ r=unaryShape X at hr
  rcases hr with rfl | rfl
  · exact ⟨fun i => Fin.elim0 i,shortRow _ fun _ => rfl⟩
  · refine ⟨?_,shortRow _ fun _ => rfl⟩
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl

private def edges (_ : Unit) (_ : Bool) (_ : Unit) : Prop := True
private def label : Label grammar Unit := ⟨(),fun _ => ((),())⟩

private def leaf : ATree grammar edges label :=
  .node (leafShape ()) (.inl rfl) (fun v => Fin.elim0 v.1)
    (fun _ => .cons True.intro (.nil ())) (fun i => Fin.elim0 i)

private def wrapped : ATree grammar edges label :=
  .node (unaryShape ()) (.inr rfl) (fun _ => ((),()))
    (fun _ => .child (.nil ())) (fun _ => leaf)

private theorem repeated : Route wrapped [label,label] :=
  .down 0 (.single leaf)

example : wrapped.weight = leaf.weight ∧ leaf.nodes<wrapped.nodes := by decide

example : ∃ b, Improves b wrapped :=
  repeated.repeated_improves grammarGood (by simp)

example : ¬ Minimal wrapped := by
  intro h
  have hnd := repeated.nodup_of_minimal grammarGood h
  simp at hnd
