import P11.LocalPeriodNativeCodes

open P11.FixedTyping
open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.LocalPeriod
open FreeMonoid

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : Nat) : Parse g () := .leaf (a := a) trivial
private def short : Parse g () := leaf 9
private def block : Parse g () := .fork trivial (leaf 1) (leaf 2)
private def rest : Parse g () := .fork trivial block block
private def p : Parse g () := .fork trivial block rest
private def lv : ParseContext g () () := .left (Z := ()) trivial (.left trivial .hole (leaf 2)) rest
private def rw₀ : ParseContext g () () :=
  .right (V := ()) trivial block (.right (V := ()) trivial block (.left trivial .hole (leaf 2)))
private def v : FramedSite p () [1,2] 3 0 :=
  ⟨⟨leaf 1,lv,rfl⟩,by decide,by decide⟩
private def w : FramedSite p () [1,2] 3 0 :=
  ⟨⟨leaf 1,rw₀,rfl⟩,by decide,by decide⟩
private def sc : ShortChoice g 1 := fun _ => ⟨short,Nat.le_refl 1⟩

-- Both actual sites are replaced while an entire old copy remains
-- between them, and the comparison changes only the left site.
example : CommonContext g.lang
    (ofList [9,2]*ofList [1,2]*ofList [9,2])
    (ofList [9,2]*ofList [1,2,1,2]) :=
  FramedSite.both_installations_share_context sc v w short (pre:=[]) (post:=[])
    (by decide) (by decide) (by simp [g]) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example : ∃ (endSite : FramedSite p () [1,2] 3 0)
    (q : SitePath [9,2] ((2*p.height+1)*1) v endSite),
    q.vertices=[v,w] ∧ q.len=1 := by
  apply SitePath.exists_from_list sc short (pre:=[]) (post:=[]) rfl (by decide) v [w]
  · decide
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> decide
  · rfl
