import P11.CFGSharedPeriods

open P11.FixedTyping P11.FixedTyping.BinaryCFG

namespace CFGSharedSeedsSmoke

private def G : BinaryCFG Unit ℕ where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : ℕ) : Parse G () := .leaf (a := a) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q
private def aa : Parse G () := fork (leaf 0) (leaf 0)
private def base (i : ℕ) : Plan G () := .seed ⟨aa,leaf i⟩
private def both (p q : Plan G ()) : Plan G () := .both (X := ()) trivial p q

private def spread : Plan G () :=
  both (both (base 1) (base 2)) (both (base 3) (both (base 4) (base 5)))

/-- Two guarded changes succeed with no physical gap at all. -/
example : spread.layout.middle.map (fun x => x.1.length) = [0,0,0,0] := rfl
example : (spread.replaySeeds (Layout.oddPick 2) 0).yield = [0,0,2,0,0,4,0,0] := rfl
example : Guards 0 2 ((spread.replaySeeds (Layout.oddPick 2) 0).yield) := by
  change Guards 0 2 [0,0,2,0,0,4,0,0]
  exact Guards.suc [0] [2] [0,4,0,0] (by decide)
    (Guards.suc [] [4] [0] (by decide) (.zero [0]))

/-- With only one separator between different changed letters,
one cannot reuse it to produce two disjoint guards. -/
example : ¬ Guards 0 2 [0,2,0,4,0] := by
  intro h
  have hl := h.length_bound
  simp at hl

private def p : Parse G () := fork (fork aa aa) (fork aa aa)
private def marked : Mark G p := .both (.both (.atRoot aa (leaf 1)) (.atRoot aa (leaf 2)))
  (.both (.atRoot aa (leaf 3)) (.atRoot aa (leaf 4)))

example : ((marked.keepAt (fun i => i==0 || i==3) 0).map fun m =>
    m.selected.map fun x => x.2.after.yield).getD [] = [[1],[4]] := rfl

/-- Limit a uniform replacement to two of four eligible occurrences. -/
example : (marked.replaceFirst (Mark.chooseLabel () (leaf 8)) 2).yield = [8,8,0,0,0,0] := rfl

end CFGSharedSeedsSmoke
