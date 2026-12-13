import P13.SiteComplete
import P13.ImageDescent

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
private def leaf (a : Char) : Parse grammar () := .leaf (a:=a) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def two := fork (leaf 'a') (leaf 'a')
private def inner : ParseContext grammar () () := .left trivial .hole two
private def C : ParseContext grammar () () := .right trivial two inner
private def p := C.plug (leaf 'a')
private def g : GuardedFrame p () ['a'] 5 0 :=
  ⟨⟨⟨leaf 'a',C,rfl⟩,by decide,by decide⟩,by decide,by decide⟩

example : g.lo=1 ∧ g.hi=4 := by decide

-- The literal padded spelling uses a whole protected a on each
-- side of b, without replacing those two original leaves.
example : (C.plug (leaf 'b')).yield =
    p.yield.take g.lo++"aba".toList++p.yield.drop g.hi :=
  g.single_spelling (by decide) (u:=[]) (v:=[]) rfl rfl (leaf 'b')

example : scale 3 4=162 := by decide
