import P13.ImageReturn
import P13.CrossingFamily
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

private def leaf (a : Char) : Parse allRules () := .leaf (a:=a) trivial

private def fork (a b : Parse allRules ()) : Parse allRules () := .fork trivial a b

private def fourLetters : Parse allRules () :=
  fork (fork (leaf 'a') (leaf 'b')) (fork (leaf 'c') (leaf 'd'))

private def fourOffsets : Finset ℕ := {0,1,2,3}

example : ∃ (Y : Unit) (q : Parse allRules Y) (C : ParseContext allRules Y ()),
    C.plug q=fourLetters ∧ fourLetters.yield=C.prefixWord++q.yield++C.suffixWord ∧
    (intervalMarks fourOffsets C.prefixWord.length q.yield.length).card=2 := by
  apply P13.Crossing.four_mark_cut fourLetters fourOffsets (by decide)
  intro i hi
  have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simpa [fourOffsets] using hi
  change i<4
  omega

-- With four separators at 0,2,4,6 the window [1,5) meets just the
-- middle pair. It includes an incomplete left neighbor.
example : (1≤0 ∧ 2<1+4 ∧ 1+4≤4) ∨ (0<1 ∧ 1≤2 ∧ 4<1+4 ∧ 1+4≤6) ∨
    (2<1 ∧ 1≤4 ∧ 6<1+4) :=
  P13.Crossing.consecutive_pair (a:=0) (b:=2) (c:=4) (d:=6) (l:=1) (r:=4) (by decide) (by decide) (by decide) (by decide)

-- Instantiate the full bound, including automatic cutting of the
-- successful parse and assembly of the exact literal neighbors.
private def xOne (_ : Fin 1) : List Char := ['a']
private def yOne (_ : Fin 1) : List Char := ['b']

example : 1≤3*Fintype.card Unit*(4+1)^2 := by
  apply P13.Crossing.crossing_bound (G:=allRules) (m:=1) (Λ:=4) [] [] xOne yOne
  · intro i; change ['a']≠[]; decide
  · intro i; change ['b']≠[]; decide
  · intro i j
    exact (fork (fork (leaf 'a') (leaf 'a')) (fork (leaf 'b') (leaf 'b'))).mem_lang (by trivial)
  · intro i j; change 4≤4; decide
  · intro i j i' hne; exact (hne (Subsingleton.elim _ _)).elim
  · intro i j j' hne; exact (hne (Subsingleton.elim _ _)).elim
  · intro i j i' hne; exact (hne (Subsingleton.elim _ _)).elim
