import P13.CFLPumping

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.CFGPumping

private def G : NullableBinaryCFG Unit Unit where
  initial := {()}
  empty := fun _ => True
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def letter : G.Parse () := .leaf (a:=()) trivial
private def two : G.Parse () := .fork trivial letter letter
private def four : G.Parse () :=
  .unit (Y:=()) trivial (.fork trivial (.empty (X:=()) trivial) (.fork (X:=()) trivial two two))

-- Long parse contains a genuine nullable side and a unit step.
example : four.yield = [(),(),(),()] := rfl

example :
    ∃ u v x y z : List Unit, four.yield=u++(v++x++y)++z ∧
      (v++x++y).length≤4 ∧ v++y≠[] ∧
      ∀ n : ℕ, ∃ p : G.Parse (),p.yield=u++(List.replicate n v).flatten++x++
        (List.replicate n y).flatten++z :=
  nullable_binary_pumping () four.yield ⟨four,rfl⟩ (by decide)

-- The separation ranges over arbitrary finite CFG right-hand sides.
example (C : GeneralCFG (Fin 3) P13.Examples.Crossing.Letter) :
    ¬∀ w : List P13.Examples.Crossing.Letter,
      FreeMonoid.ofList w∈C.lang ↔ P13.Examples.Crossing.wellFormed w :=
  crossing_not_generated_by_cfg C
