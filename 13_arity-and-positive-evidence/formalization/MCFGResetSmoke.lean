import P13.MCFGPostorder

open P13.MCFG

private abbrev fan (_ : Unit) := 1

private abbrev base (X : Unit) : Shape Bool Unit fan X :=
  ⟨0,Fin.elim0,⟨fun _ => [.inl true],by intro; simp,.refl _⟩⟩

private abbrev grow (X : Unit) : Shape Bool Unit fan X :=
  ⟨1,fun _ => X,⟨fun _ => [.inl true,.inr ⟨0,0⟩],by intro; simp,.refl _⟩⟩

private abbrev join (X : Unit) : Shape Bool Unit fan X :=
  ⟨2,fun _ => X,⟨fun _ => [.inr ⟨0,0⟩,.inr ⟨1,0⟩],by intro; simp,.refl _⟩⟩

private abbrev g : Grammar Bool Unit :=
  ⟨fan,fun _ => Nat.zero_lt_succ _,fun X => {r | r=base X ∨ r=grow X ∨ r=join X}⟩

private def leaf (X : Unit) : Tree g X :=
  .node (base X) (.inl rfl) (fun i => Fin.elim0 i)

private def long (X : Unit) : Tree g X :=
  .node (grow X) (.inr (.inl rfl)) (fun _ => leaf X)

private def plan : ShortPlan g :=
  ⟨leaf,fun _ t => t.weight_positive⟩

private theorem thick : ThicknessLE g () 2 := by
  intro X r hr
  cases X
  change r=base () ∨ r=grow () ∨ r=join () at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨leaf (),.root _ _,by decide⟩
  · exact ⟨long (),.root _ _,by decide⟩
  · exact ⟨Tree.node (join ()) (.inr (.inr rfl)) (fun _ => leaf ()),.root _ _,by decide⟩

example : plan.debit (base ()) = 0 := by decide
example : plan.debit (grow ()) = 1 := by decide

private def inside : TreeFrame g () () :=
  .node (grow ()) (.inr (.inl rfl)) (fun _ => leaf ()) 0 (.hole ())

example : (inside.plug (plan.resetChildren (grow ()) (.inr (.inl rfl)))).weight =
    (inside.plug (plan.tree ())).weight+1 :=
  inside.reset_saves plan _ (.inr (.inl rfl))

example : plan.τ ()≤2 := plan.τ_le_thickness thick ()

example : (Savings.levels 0 [0,1,0,2,0]).toFinset.card=3 := by decide

example : ∃ x, x∈Savings.levels 0 [0,1,0,2,0] ∧ x≤3 ∧ 3<x+2 ∧
    ∀ y∈Savings.levels 0 [0,1,0,2,0], y≤3 → y≤x := by
  apply Savings.greatest_level (rem:=2)
  · simp
  · decide
  · decide

private def split : Tree g () :=
  .node (join ()) (.inr (.inr rfl)) (fun i => if i=0 then long () else leaf ())

-- The left child has a visit of cost 1 before the right leaf visit.
-- Reversing the order would give [0,0,1,1].
example : plan.debits split=[0,1,0,1] := by decide

example : ∃ states : List (Overlay g ()×ℕ),
    ResetWalk plan () split states (plan.tree ()) ∧
    states.map Prod.snd=[0,1,0,1] ∧
    ∀ s∈states, s.1.mass plan≤6 := by
  obtain ⟨ss,hw,hf,_,hd⟩ := actual_postorder plan thick split
  refine ⟨ss,hw,?_,?_⟩
  · exact hd
  · intro s hm
    exact hf s hm
