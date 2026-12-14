import P13.Stage5ConsecutiveReplay
import P13.Stage5ConsecutiveSelection

open P13 P13.OneHole P13.OneHole.Stage5
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def one := leaf 'a'
private def two := fork one one
private def preFive := fork (fork two two) one
private def outer : ParseContext grammar () () := .right (V:=()) trivial preFive (.left trivial .hole one)
private def source := outer.plug two
private def a : PosWord Char := ⟨FreeMonoid.ofList ['a'], by
  intro h
  have hh := congrArg FreeMonoid.length h
  change 1=0 at hh
  omega⟩
private def site : GuardedFrame source () a.val.toList 8 0 :=
  ⟨⟨⟨two,outer,rfl⟩, by decide, by decide⟩,by decide,by decide⟩
private def g (_ : ℕ) := site
private def start (i : ℕ) := if i=0 then 0 else if i=1 then 4 else 8
private def middle := FreeMonoid.ofList ['a','b','a']

-- Physical source is aaaaaaaa. Keep the first four copies,
-- then change the inner pair at cuts 5 and 7 to the letter b.
example : ∃ d : ParseChange source 0 8, d.factor=['a','a','a','a','a','b','a'] := by
  obtain ⟨d,hd⟩ := literal_consecutive_replay (p:=source) a middle
    (pre:=[]) (post:=[]) (R:=8) (by rfl) g start (leaf 'b')
    (w:=4) (d:=4) (i:=0) (m:=1) (by decide)
    (by
      intro j hj hm
      have hh : j=1 := by omega
      subst j
      exact ⟨rfl,rfl,rfl⟩)
    (by
      intro j hj
      have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl|rfl <;> decide)
    (by
      intro j hj
      have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl|rfl <;> decide)
  exact ⟨d,congrArg FreeMonoid.toList hd⟩

-- The two groups use five starts exactly, without a sixth unused buffer.
example : consecutiveStop (3*·) 1 0=consecutiveStart (3*·) 1 1 ∧
    consecutiveStop (3*·) 1 1=12 := by decide

#check @consecutive_replay_certificate
#check @retain_consecutive_half
