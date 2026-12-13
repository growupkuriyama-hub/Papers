import P13.ImageReturn
import P13.CrossingCut
import P11.LowerCodeWords
import P13.OneHolePowers

open P13 P11.FixedTyping

private instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def ws : List (WithOne Unit) := [1,1]

-- The extremal case has 2|S|+1 = 3 positions, and both intervals
-- contain one intervening factor, allowed to be the fresh identity.
example : ∃ i j k, i<j ∧ j<k ∧ k≤ws.length ∧
    ImageReturn.anchor () ((ws.take j).drop i)=() ∧
    ImageReturn.anchor () ((ws.take k).drop j)=() :=
  ImageReturn.returns_at_constant_image () ws (by decide) (fun j _ =>
    congrArg (fun u : Unit => (ImageReturn.image (u : WithOne Unit)).ncard) (Subsingleton.elim _ _))

example : ¬∃ i j k : ℕ, i<j ∧ j<k ∧ k≤1 := by omega

private def a : PosWord Char :=
  ⟨FreeMonoid.of 'a',fun h => by have h' := congrArg FreeMonoid.length h; simp at h'⟩

private def oneType : PosWord Char →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩

private def lang : Set (Word Char) := {a.val}

private theorem cutoff : OneHole.BelowPeriod lang a 2 := by
  intro d hd hR hD
  have h0 : (1 : Word Char)*a.val*1∈lang := by simp [lang]
  have h1 := (hD 1 1).mp h0
  have he : a.val^(1+d)=a.val := by simpa [lang] using h1
  have hlen := congrArg FreeMonoid.length he
  rw [P11.FixedTyping.LowerCodeWords.len_pow] at hlen
  simp [a] at hlen
  omega

example : ∀ l r : Word Char, ¬(l*a.val^1*r∈lang ∧ l*a.val^2*r∈lang) :=
  OneHole.distinct_powers oneType a (subOne_singleton oneType a.val) rfl cutoff
    (by decide) (by decide) (by decide)

open P11.FixedTyping.BinaryCFG

private def allRules : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def fourLetters : Parse allRules () :=
  .fork trivial (.fork trivial (.leaf (a:='a') trivial) (.leaf (a:='b') trivial))
    (.fork trivial (.leaf (a:='c') trivial) (.leaf (a:='d') trivial))

private def fourOffsets : Finset ℕ := {0,1,2,3}

example : ∃ (Y : Unit) (q : Parse allRules Y) (C : ParseContext allRules Y ()),
    C.plug q=fourLetters ∧ fourLetters.yield=C.prefixWord++q.yield++C.suffixWord ∧
    (intervalMarks fourOffsets C.prefixWord.length q.yield.length).card=2 := by
  apply P13.Crossing.four_mark_cut fourLetters fourOffsets (by decide)
  intro i hi
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simpa [fourOffsets] using hi
  change i<4
  omega
