import P11.CFGCertifiedRegions

open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.BinaryCFG.CutFrontier
open FreeMonoid

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : Nat) : Parse g () := .leaf (a := a) trivial
private def branch (a b : Parse g ()) : Parse g () := .fork trivial a b
private def p : Parse g () := branch (leaf 1) (leaf 2)
private def c₁ : ParseContext g () () := .left trivial .hole (leaf 2)
private def c₂ : ParseContext g () () := .right trivial (leaf 1) .hole
private def u : BatchSite p () := ⟨leaf 1,c₁,rfl⟩
private def v : BatchSite p () := ⟨leaf 2,c₂,rfl⟩
private def a : Region p 0 1 := Region.atSite u (branch (leaf 10) (leaf 11))
private def b : Region p 1 2 := Region.atSite v (leaf 21)
private def run : Recipe p 0 2 := .add a true (.add b true (.empty 2))

example : run.word = [10,11,21] := rfl
example : ofList [10,11,21] ∈ g.lang := run.accepted (by simp [g])
example : (Recipe.add a true (.add b false (.empty 2))).word ≠ [10,11,21] := by decide

private def short : ShortChoice g 1 := fun _ => ⟨leaf 9,Nat.le_refl 1⟩
example : ∃ span : Region p 1 2, span.word false=[2] ∧ (span.word true).length ≤ 5 := by
  obtain ⟨span,ho,hs⟩ := Region.exists_short short p (l:=1) (r:=2) (by decide) (by decide)
  exact ⟨span,ho.trans rfl,hs.trans (by decide)⟩
