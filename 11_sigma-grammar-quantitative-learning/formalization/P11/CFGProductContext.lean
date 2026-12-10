import P11.CFGTransducerProduct

/-! A positive-output focus survives the transducer product at its
original occurrence. Silent siblings become unit rules with their
state transitions certified; both exterior words are tracked exactly. -/

namespace P11.FixedTyping.LetterTransducer.Product

open BinaryCFG

variable {Q A B N : Type*} {G : BinaryCFG N A} {F : LetterTransducer Q A B}

/-- A raw context and two exterior runs lift without a separate
completeness argument for the entire plugged word. The output hole
can be filled with any positive parse of the specified product cell. -/
theorem lift_context {X Y : N} (c : ParseContext G X Y)
    {s i j t : Q} {l r : List B}
    (hl : F.Run s c.prefixWord l i) (hr : F.Run j c.suffixWord r t) :
    ∃ d : ParseContext (grammar G F) (X,i,j) (Y,s,t),
      d.prefixWord=l ∧ d.suffixWord=r := by
  induction c generalizing s t l r with
  | hole =>
    cases hl
    cases hr
    exact ⟨.hole,rfl,rfl⟩
  | unit rule c ih =>
    obtain ⟨d,hd,he⟩ := ih hl hr
    exact ⟨.unit (.raw rule) d,hd,he⟩
  | left rule c sib ih =>
    obtain ⟨m,inner,outer,rfl,hinner,houter⟩ := Run.split c.suffixWord sib.yield hr
    obtain ⟨d,hd,he⟩ := ih hl hinner
    by_cases hs : outer=[]
    · subst outer
      exact ⟨.unit (.keepLeft rule ⟨sib,houter⟩) d,hd,by simpa using he⟩
    · obtain ⟨q,hq⟩ := parse_complete sib houter hs
      exact ⟨.left (.raw rule) d q,hd,by simp [ParseContext.suffixWord,he,hq]⟩
  | right rule sib c ih =>
    obtain ⟨m,outer,inner,rfl,houter,hinner⟩ := Run.split sib.yield c.prefixWord hl
    obtain ⟨d,hd,he⟩ := ih hinner hr
    by_cases hs : outer=[]
    · subst outer
      exact ⟨.unit (.keepRight rule ⟨sib,houter⟩) d,hd,by simpa using he⟩
    · obtain ⟨q,hq⟩ := parse_complete sib houter hs
      exact ⟨.right (.raw rule) q d,by simp [ParseContext.prefixWord,hd,hq],he⟩

end P11.FixedTyping.LetterTransducer.Product
