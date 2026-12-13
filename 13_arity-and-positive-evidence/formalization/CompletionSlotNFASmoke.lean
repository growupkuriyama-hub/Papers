import P13.CompletionSlotNFA

open P13 P13.Completion P13.Completion.SlotNFA P13.MCFG P11.FixedTyping

private instance : Semigroup Bool where
  mul := (· || ·)
  mul_assoc := Bool.or_assoc

private def seenTrue : PosWord Bool →ₙ* Bool where
  toFun w := w.val.toList.any id
  map_mul' x y := by
    change (x.val*y.val).toList.any id=(x.val.toList.any id || y.val.toList.any id)
    rw [FreeMonoid.toList_mul,List.any_append]

private def singleton (a : Bool) : PosWord Bool :=
  ⟨FreeMonoid.of a, fun h => by
    have hl := congrArg FreeMonoid.length h
    simp at hl⟩

private def pattern : List (Atom Bool Bool) :=
  [.slot {true}, .slot {false}, .letter true]

private def exampleWord : Word Bool := (singleton true).val*((singleton false).val*(FreeMonoid.of true*1))

-- Adjacent slots have genuinely distinct tests. The first slot's
-- accumulated true must not leak into the second slot.
example : Path (edge seenTrue pattern) (start pattern) exampleWord.toList (final pattern) := by
  apply (accepts_iff_realizes seenTrue pattern exampleWord).mpr
  exact .slot {true} (singleton true) rfl (.slot {false} (singleton false) rfl (.letter true .nil))

example : Fintype.card (State pattern)=10 :=
  card_state pattern

-- No epsilon run can satisfy a nonempty tested slot, even a slot
-- that permits every semigroup value.
example : ¬Path (edge seenTrue [.slot Set.univ]) (start [.slot Set.univ])
    [] (final [.slot Set.univ]) := by
  intro h
  have hr := (accepts_iff_realizes seenTrue [.slot Set.univ] 1).mp h
  exact hr.positive (by simp) rfl
