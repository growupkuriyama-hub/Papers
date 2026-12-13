import P13.CompletionResidueTuple

open P13 P13.Completion P13.MCFG.TreeFrame P11.FixedTyping

private def pos (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],fun h => List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩

private def rs : List (Retained Char 2) :=
  [.component 1 (pos 'b'), .letter '#', .component 0 (pos 'a')]

private theorem once : ∀ i, holeCount i (rs.map Retained.token)=1 := by decide

example : ∃ y : Tuple Char 2, y 0=pos 'a' ∧ y 1=pos 'b' ∧
    spelling y (rs.map Retained.token)=(rs.map Retained.word).prod := by
  obtain ⟨ys,hy,hs⟩ := retained_tuple rs once
  obtain ⟨v,hv,hu⟩ := Retained.one_value (once 0)
  obtain ⟨w,hw,hv'⟩ := Retained.one_value (once 1)
  exact ⟨ys,(hu _ (hy 0)).trans (hu _ (by simp [rs])).symm,
    (hv' _ (hy 1)).trans (hv' _ (by simp [rs])).symm,hs rs (by simp)⟩

example : holeCount (1 : Fin 2) ((rs++rs).map Retained.token)=2 := by decide

private def rows : List (List (Token Char 2)) :=
  [[.hole 1],[.letter '#'],[],[.hole 0]]

example : touchedCount rows ≤ 2 := touched_count_le rows (by decide)
example : touchedCount rows = 2 := by decide
