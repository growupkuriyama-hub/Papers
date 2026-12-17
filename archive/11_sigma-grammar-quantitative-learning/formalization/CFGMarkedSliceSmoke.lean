import P11.CFGRawOutsideTransport

open P11.FixedTyping BinaryCFG AlignedBlocks

namespace MarkedSliceSmoke

def g : BinaryCFG ℕ Bool where
  initial X := X=0
  terminal X a := ((X=1 ∨ X=6) ∧ a=false) ∨ ((X=4 ∨ X=5) ∧ a=true)
  single := fun _ _ => False
  pair X Y Z := (X=0 ∧ Y=1 ∧ Z=2) ∨ (X=2 ∧ Y=3 ∧ Z=4) ∨ (X=3 ∧ Y=5 ∧ Z=6)

def p : g.Parse 2 :=
  .fork (Y:=3) (Z:=4) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    (.fork (Y:=5) (Z:=6) (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
      (.leaf (a:=true) (Or.inr ⟨Or.inr rfl,rfl⟩))
      (.leaf (a:=false) (Or.inl ⟨Or.inr rfl,rfl⟩)))
    (.leaf (a:=true) (Or.inr ⟨Or.inl rfl,rfl⟩))

def c : g.ParseContext 2 0 :=
  .right (Z:=1) (Or.inl ⟨rfl,rfl,rfl⟩)
    (.leaf (a:=false) (Or.inl ⟨Or.inl rfl,rfl⟩)) .hole

def tok : Block Bool 2 := ⟨[true,false],rfl⟩

-- Both outer runs are silent. The right fringe deletes the entire
-- old remainder, and the marked core nevertheless remains reachable.
example :
    let H := sliceGrammar (SuffixAugment.grammar g [true]) 2 [false] [true]
    let e := emptyBuffer 2 [false] [true] (by decide)
    let X := (SuffixAugment.core (suffixCell 2 [true]),e,e)
    ∃ h : H.Reach X, ∃ q : (trimReach H).Parse ⟨X,h⟩, q.yield=[tok] := by
  dsimp only
  obtain ⟨d,q,hq,hl,hr⟩ :=
    SuffixAugment.expose (r:=[true]) c p (v:=[true,false]) (by decide) rfl
  exact aligned_focus (by decide) [false] [true] [] [tok] [] d q
    hl hq hr (by decide) ⟨0,rfl,rfl⟩

-- Empty remainder is a unit option, not an epsilon leaf.
example : ∃ d : ParseContext (SuffixAugment.grammar g [])
    (SuffixAugment.core (suffixCell 2 [])) (SuffixAugment.raw [] 0),
    ∃ q : (SuffixAugment.grammar g []).Parse (SuffixAugment.core (suffixCell 2 [])),
    q.yield=p.yield ∧ d.prefixWord=c.prefixWord ∧ d.suffixWord=c.suffixWord := by
  simpa using SuffixAugment.expose (r:=[]) c p p.yield_ne_nil (by simp)

-- Negative control: an empty suffix helper cannot supply a parse.
example (q : (LiteralSuffix.grammar ([] : List Bool)).Parse (SuffixAugment.anchor [])) : False :=
  q.yield_ne_nil (LiteralSuffix.sound q)

end MarkedSliceSmoke
