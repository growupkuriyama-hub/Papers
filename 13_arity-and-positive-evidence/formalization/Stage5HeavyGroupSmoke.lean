import P13.Stage5HeavyGroup

open P11.FixedTyping P13.AppendixHeavy P13.AppendixHeavy.Stage5

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def s : PosWord Nat →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩
private def x : Entry Nat := ⟨[0],[1],[]⟩

-- The shortest replacement really may be empty, and both cuts remain valid.
example (K : MinimalIdeal Unit) (heK : () ∈ K.carrier) :
    ∃ i j : ℕ, i<j ∧ j≤1 ∧
      (onlyInterval [x] [2] i j).length<3 ∧
      val s [0,1,2]=val s (onlyInterval [x] [2] i j) := by
  let u : Corner () := ⟨(),rfl,rfl⟩
  letI : Unique (Corner ()) := ⟨⟨u⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have hAll : ∀ d : Unit,d*d=d → d∈K.carrier := by intro d _; cases d; exact heK
  exact buffered_interval_group rfl heK s hAll [x] [2] (by simp)
    (by simp [x]) (by simp [x]) (by simp)

#check @marked_antichain_group
