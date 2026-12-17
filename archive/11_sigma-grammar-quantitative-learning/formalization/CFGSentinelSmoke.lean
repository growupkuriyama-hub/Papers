import P11.CFGSentinelCode
import P11.CFGBaseSeeds

open P11.FixedTyping P11.FixedTyping.BinaryCFG

namespace CFGSentinelSmoke

private def G : BinaryCFG Unit ℕ where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : ℕ) : Parse G () := .leaf (a := a) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q

private def seed : Plan G () := .seed ⟨leaf 0, leaf 9⟩
private def gap₁ : Swap G () := ⟨fork (leaf 1) (leaf 1), leaf 6⟩
private def gap₂ : Swap G () := ⟨fork (leaf 2) (leaf 2), leaf 7⟩

private def left (p : Plan G ()) (s : Swap G ()) : Plan G () :=
  .left (X := ()) trivial p s
private def right (s : Swap G ()) (p : Plan G ()) : Plan G () :=
  .right (X := ()) trivial s p
private def both (p q : Plan G ()) : Plan G () :=
  .both (X := ()) trivial p q

private def p : Plan G () :=
  right ⟨leaf 3,leaf 8⟩
    (left (both (left seed gap₁) (both (left seed gap₂) (both seed seed)))
      ⟨leaf 4,leaf 8⟩)

example : p.original.yield = [3,0,1,1,0,2,2,0,0,4] := rfl

/-- The second gap is switched, not the first one or either exterior. -/
example : (p.replay (fun i => i == 2) true 0).yield = [3,9,1,1,9,7,9,9,4] := rfl

example : (p.replay (fun i => i == 1) true 0).yield = [3,9,6,9,2,2,9,9,4] := rfl

/-- Adjacent final seeds constitute a genuine empty third gap. -/
example : (p.layout.middle.map fun x => x.1.length) = [1,1,0] := rfl

private def reached : ParseContext G () () := .right (Z := ()) (V := ()) trivial (leaf 5)
  (.left (Y := ()) (Z := ()) (V := ()) trivial .hole (leaf 6))

example : (reached.plug (p.replay (fun i => i == 2) true 0)).yield =
    [5,3,9,1,1,9,7,9,9,4,6] := rfl

private def original : Parse G () := fork (fork (leaf 0) (fork (leaf 4) (leaf 4))) (leaf 0)
private def marks : Mark G original :=
  .both (.left (.atRoot (leaf 0) (leaf 9))) (.atRoot (leaf 0) (leaf 9))

private def short : ShortChoice G 1 := fun {X} _ =>
  match X with | () => ⟨leaf 1,by decide⟩

example : (marks.compile short).original = original := marks.compile_original short
example : ((marks.compile short).replay (fun i => i == 1) true 0).yield = [9,1,9] := rfl

/-- Count the single minimal length-two seed, not its marked ancestors. -/
example : original.seedCount (Parse.baseLayer 1) = 1 := rfl
example : ((original.minimalMarks (Parse.baseLayer 1)).map fun m =>
    m.selected.map fun x => x.2.before.yield).getD [] = [[4,4]] := rfl

/-- With all leaves marked, a parent count is the sum of child counts. -/
example : original.seedCount (Parse.baseLayer 0) = 4 := rfl
example : original.seedCount (Parse.nextLayer (Parse.baseLayer 0) 2) = 1 := rfl

end CFGSentinelSmoke
