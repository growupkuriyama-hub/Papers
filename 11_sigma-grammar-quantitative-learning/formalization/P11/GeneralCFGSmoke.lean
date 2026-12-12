import P11.GeneralWordEvidence

namespace P11.FixedTyping.GeneralCFGSmoke

open GeneralCFG FreeMonoid

-- The first rule has mixed terminal/nonterminal positions; the
-- second produces the empty word and the last two form a unit cycle.
private def G : GeneralCFG (Fin 3) Bool where
  initial := {0}
  rules := {(0, [.inl false, .inr 1, .inr 2, .inl false]),
    (1, []), (1, [.inr 2]), (2, [.inr 1]), (2, [.inl true])}

private theorem nullable : G.Parse [.inr 1] [] :=
  .step (by decide : (1, []) ∈ G.rules) .nil .nil

private theorem second : G.Parse [.inr 2] [true] :=
  .step (by decide : (2, [.inl true]) ∈ G.rules) (.letter .nil) .nil

example : ofList [false,true,false] ∈ G.binary.lang := by
  rw [G.binary_lang]
  exact ⟨0, by decide, _, .step
    (by decide : (0,[.inl false,.inr 1,.inr 2,.inl false]) ∈ G.rules)
    (.letter (nullable.append (second.append (.letter .nil)))) .nil, rfl⟩

example : G.binaryTable.presentationSize ≤ 8 * G.presentationSize :=
  G.binary_size_bound

-- The executable table contains no wrapper for an unused letter.
private def onlyFalse : GeneralCFG Unit Bool where
  initial := {()}
  rules := {((), [.inl false]), ((), [])}

example : onlyFalse.binaryTable.letter.card = 1 := by decide

-- Zero-rule presentations do not generate even the empty word.
private def noRules : GeneralCFG Unit Bool where
  initial := {()}
  rules := ∅

example : noRules.binary.lang = ∅ := by
  rw [noRules.binary_lang]
  ext w
  constructor
  · rintro ⟨_, _, u, p, _⟩
    cases p with
    | step hr _ _ => exact (Finset.not_mem_empty _ hr).elim
  · simp

end P11.FixedTyping.GeneralCFGSmoke
