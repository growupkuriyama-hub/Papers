import P13.MCFGTapeCut

open P13 P13.MCFG P13.MCFG.TreeFrame P13.Completion P11.FixedTyping

private def x : Tuple Char 1 := fun _ =>
  ⟨FreeMonoid.ofList ['a','b'],fun h =>
    List.cons_ne_nil 'a' ['b'] (FreeMonoid.ofList.injective h)⟩

private def ps : List (Token Char 1) := [.letter '#',.hole 0,.letter '!']
private def ws : List (Word Char) :=
  [FreeMonoid.of '#',FreeMonoid.ofList ['a','b'],FreeMonoid.of '!']

private theorem only_prefix {pre post : List (Token Char 1)} {i : Fin 1}
    (h : ps=pre++Token.hole i::post) : pre=[Token.letter '#'] := by
  cases pre with
  | nil => cases h
  | cons c cs =>
    change Token.letter '#' :: Token.hole 0 :: [Token.letter '!'] =
      c :: (cs++Token.hole i::post) at h
    obtain ⟨h₁,h₂⟩ := List.cons.inj h
    subst c
    cases cs with
    | nil => rfl
    | cons z zs =>
      obtain ⟨_,h₃⟩ := List.cons.inj h₂
      cases zs with
      | nil => cases h₃
      | cons z zs =>
        change [Token.letter '!'] = z :: (zs++Token.hole i::post) at h₃
        have h₄ := congrArg List.length h₃
        simp only [List.length_cons,List.length_nil,List.length_append] at h₄
        omega

-- The marked end letters allow both exterior splits, but not the
-- interior cut between the two letters of the selected component.
example : ¬SafeCut x 2 ps := by
  intro h
  exact h [.letter '#'] 0 [.letter '!'] rfl (by decide)

example : ∃ rows : List (List (Token Char 1)), rows.flatten=ps ∧ rows.map (spelling x)=ws := by
  apply cut_all_marked_words ps ws rfl
  intro k hk
  change k∈[1,3,4] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · right; right; right
    exact ⟨0,rfl,fun pre i post h => by
      rw [only_prefix h]
      exact fun b => (by decide : ¬(1≤0 ∧ 0<1+2)) b⟩
  · right; right; left
    intro pre i post h
    rw [only_prefix h]
    exact fun b => (by decide : ¬(1≤3 ∧ 3<1+2)) b
  · exact .inr (.inl rfl)
