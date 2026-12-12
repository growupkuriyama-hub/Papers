import P11.LocalPeriodSiteGroup
import P11.LocalPeriodFringePlan

open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.LocalPeriod

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def l₁ : Parse g () := .leaf (a := 1) trivial
private def l₂ : Parse g () := .leaf (a := 2) trivial
private def short : Parse g () := .leaf (a := 9) trivial
private def block : Parse g () := .fork trivial l₁ l₂
private def whole : Parse g () := .fork trivial block block

private def firstPath : ParseContext g () () :=
  .left (Z := ()) trivial (.left trivial .hole l₂) block

private def secondPath : ParseContext g () () :=
  .right (V := ()) trivial block (.left trivial .hole l₂)

private def a : FramedSite whole () [1,2] 2 0 :=
  ⟨⟨l₁,firstPath,rfl⟩,by decide,by decide⟩
private def b : FramedSite whole () [1,2] 2 0 :=
  ⟨⟨l₁,secondPath,rfl⟩,by decide,by decide⟩

example : a.hi = b.lo ∧ b.hi=4 := by decide
example : a.replacement short=b.replacement short ∧ b.replacement short=[9,2] := by decide
example : (firstPath.plug short).yield=[9,2,1,2] ∧ (secondPath.plug short).yield=[1,2,9,2] := by decide

example : (secondPath.plug short).yield =
    whole.yield.take b.lo ++ b.replacement short ++ whole.yield.drop b.hi :=
  b.replay_spelling (pre:=[]) (post:=[]) (by decide) (by decide) short

example :
    ∃ m : Mark g whole, (∃ x ∈ m.locations 0, x.1=0) ∧
      ∃ z ∈ m.locations 0, z.1+z.width=4 := by
  obtain ⟨m,_,_,_,hb⟩ := FramedSite.protect_group_boundaries
    (p:=whole) (pre:=[]) (post:=[]) (by decide) (by decide) short [a,b]
    (by simp) (by decide)
  obtain ⟨x,hx,hl⟩ := (hb a List.mem_cons_self).1
  obtain ⟨z,hz,hr⟩ := (hb b (by simp)).2
  refine ⟨m,⟨x,hx,?_⟩,⟨z,hz,?_⟩⟩
  · exact hl.trans (by decide)
  · exact hr.trans (by decide)
