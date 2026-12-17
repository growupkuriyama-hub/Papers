import P11.CFGCertifiedRegions
import P11.CFGShortReaching

/-! An accepting exterior is fixed independently of every internal
replacement. This lets a locally shortest derivation start at
any reachable nonterminal, not just an initial one. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

open FreeMonoid

structure AcceptingEnvelope (G : BinaryCFG N A) (X : N) where
  left : List A
  right : List A
  accepts : ∀ q : Parse G X, ofList (left++q.yield++right)∈G.lang

namespace AcceptingEnvelope

def initial (h : X∈G.initial) : AcceptingEnvelope G X :=
  ⟨[],[],fun q => by simpa using q.mem_lang h⟩

def ofContext (c : ParseContext G X Y) (h : Y∈G.initial) : AcceptingEnvelope G X :=
  ⟨c.prefixWord,c.suffixWord, fun q => by
    rw [←c.plug_yield]
    exact (c.plug q).mem_lang h⟩

def width (aws : AcceptingEnvelope G X) : ℕ := aws.left.length+aws.right.length

theorem exists_short [Fintype N] {T : ℕ} (short : ShortChoice G T)
    (c : ParseContext G X Y) (h : Y∈G.initial) :
    ∃ e : AcceptingEnvelope G X, e.width≤Fintype.card N*T := by
  obtain ⟨d,hd⟩ := c.exists_short_reaching short
  exact ⟨ofContext d h,hd⟩

theorem accepting_recipe {p : Parse G X}
    (e : AcceptingEnvelope G X) (a : CutFrontier.Recipe p 0 p.yield.length) :
    ofList (e.left++a.word++e.right)∈G.lang := by
  have h : CutFrontier.Tiles 0 (0+p.yield.length) a.groups.flatten := by
    simpa only [Nat.zero_add] using a.tiles
  obtain ⟨q,hq⟩ := CutFrontier.replay_witnessed_tiles p 0 h a.witness a.chooseAt
  rw [a.renders] at hq
  rw [←hq]
  exact e.accepts q

end AcceptingEnvelope
end P11.FixedTyping.BinaryCFG
