import P13.MCFGResetCost
import P13.MCFGSavingLevels

open P13.MCFG

private abbrev fan (_ : Unit) := 1

private abbrev base (X : Unit) : Shape Bool Unit fan X :=
  ⟨0,Fin.elim0,⟨fun _ => [.inl true],by intro; simp,.refl _⟩⟩

private abbrev grow (X : Unit) : Shape Bool Unit fan X :=
  ⟨1,fun _ => X,⟨fun _ => [.inl true,.inr ⟨0,0⟩],by intro; simp,.refl _⟩⟩

private abbrev g : Grammar Bool Unit :=
  ⟨fan,fun _ => Nat.zero_lt_succ _,fun X => {r | r=base X ∨ r=grow X}⟩

private def leaf (X : Unit) : Tree g X :=
  .node (base X) (.inl rfl) (fun i => Fin.elim0 i)

private def long (X : Unit) : Tree g X :=
  .node (grow X) (.inr rfl) (fun _ => leaf X)

private def plan : ShortPlan g :=
  ⟨leaf,fun _ t => t.weight_positive⟩

private theorem thick : ThicknessLE g () 2 := by
  intro X r hr
  cases X
  change r=base () ∨ r=grow () at hr
  rcases hr with rfl | rfl
  · exact ⟨leaf (),.root _ _, by decide⟩
  · exact ⟨long (),.root _ _, by decide⟩

example : plan.debit (base ()) = 0 := by decide
example : plan.debit (grow ()) = 1 := by decide

private def inside : TreeFrame g () () :=
  .node (grow ()) (.inr rfl) (fun _ => leaf ()) 0 (.hole ())

example : (inside.plug (plan.resetChildren (grow ()) (.inr rfl))).weight =
    (inside.plug (plan.tree ())).weight+1 :=
  inside.reset_saves plan _ (.inr rfl)

example : plan.τ ()≤2 := plan.τ_le_thickness thick ()

example : (Savings.levels 0 [0,1,0,2,0]).toFinset.card=3 := by decide

example : ∃ x, x∈Savings.levels 0 [0,1,0,2,0] ∧ x≤3 ∧ 3<x+2 ∧
    ∀ y∈Savings.levels 0 [0,1,0,2,0], y≤3 → y≤x := by
  apply Savings.greatest_level (rem:=2)
  · simp
  · decide
  · decide
