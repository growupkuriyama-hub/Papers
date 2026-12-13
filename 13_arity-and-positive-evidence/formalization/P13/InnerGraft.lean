import P13.GuardedGroupBound

/-! A graft wholly in the strict interior of an actual occurrence
is an actual graft of that subtree. Sibling branches cannot reach
the interval, and an ancestor cannot start after its boundary. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y Z : N}

/-- The location of a genuine focus fits in its enclosing yield. -/
theorem ParseContext.prefix_add_focus_le (C : ParseContext G Y X) (q : Parse G Y) :
    C.prefixWord.length+q.yield.length≤(C.plug q).yield.length := by
  rw [C.plug_yield,List.length_append,List.length_append]
  exact Nat.le_add_right _ _

/-- Shift an actual location to the coordinates of the enclosing
subtree. The predicates compare original positions, not yields
alone: repeated identical subtrees do not cause ambiguity. -/
theorem ParseContext.inner_graft (C : ParseContext G Y X) (q : Parse G Y)
    (D : ParseContext G Z X) (u : Parse G Z)
    (h : C.plug q=D.plug u)
    (hl : C.prefixWord.length<D.prefixWord.length)
    (hr : D.prefixWord.length+u.yield.length≤C.prefixWord.length+q.yield.length) :
    ∃ E : ParseContext G Z Y, E.plug u=q ∧
      D.prefixWord.length=C.prefixWord.length+E.prefixWord.length := by
  induction C generalizing Z with
  | hole =>
    exact ⟨D,h.symm,by simp [ParseContext.prefixWord]⟩
  | unit c C ih =>
    cases D with
    | hole => simp [ParseContext.prefixWord] at hl
    | unit d D =>
      simp only [ParseContext.plug,ParseContext.prefixWord] at h hl hr
      injection h with hN hRule hChild
      cases hN
      cases hRule
      have hs := eq_of_heq hChild
      exact ih D u hs hl hr
    | left d D sib => cases h
    | right d sib D => cases h
  | left c C sib ih =>
    cases D with
    | hole => simp [ParseContext.prefixWord] at hl
    | left d D sib' =>
      simp only [ParseContext.plug,ParseContext.prefixWord] at h hl hr
      injection h with hN hV hRule hChild hSib
      cases hN
      cases hV
      cases hRule
      exact ih D u (eq_of_heq hChild) hl hr
    | unit d D => cases h
    | right d sib' D =>
      simp only [ParseContext.plug,ParseContext.prefixWord,List.length_append] at h hl hr
      injection h with hN hV hRule hLeft hRight
      cases hN
      cases hV
      cases hRule
      have he := congrArg Parse.yield (eq_of_heq hLeft)
      rw [←he] at hr
      have hlim := ParseContext.prefix_add_focus_le C q
      have hpos := List.length_pos_iff.mpr u.yield_ne_nil
      omega
  | right c sib C ih =>
    cases D with
    | hole => simp [ParseContext.prefixWord] at hl
    | unit d D => cases h
    | left d D sib' =>
      simp only [ParseContext.plug,ParseContext.prefixWord,List.length_append] at h hl hr
      injection h with hN hV hRule hLeft hRight
      cases hN
      cases hV
      cases hRule
      have he := congrArg Parse.yield (eq_of_heq hLeft)
      rw [he] at hl
      have hlim := ParseContext.prefix_add_focus_le D u
      omega
    | right d sib' D =>
      simp only [ParseContext.plug,ParseContext.prefixWord,List.length_append] at h hl hr
      injection h with hN hV hRule hSib hChild
      cases hN
      cases hV
      cases hRule
      have hs := congrArg Parse.yield (eq_of_heq hSib)
      simp only [ParseContext.prefixWord,List.length_append]
      rw [←hs] at hl hr ⊢
      obtain ⟨E,hE,hpos⟩ := ih D u (eq_of_heq hChild) (by omega) (by omega)
      exact ⟨E,hE,by omega⟩

end P13.OneHole
