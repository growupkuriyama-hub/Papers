import P11.CFGSuffixSplit
import P11.CFGLiteralSuffix
import P11.CFGReachableTrim

/-! Conservatively expose the nonempty prefix of a raw constituent
after removing a fixed suffix. This is one CFG, not a comparison
between parses in unrelated grammars. -/

namespace P11.FixedTyping.AlignedBlocks.SuffixAugment

open BinaryCFG LetterTransducer
variable {N A : Type*}
abbrev Core (N : Type*) (r : List A) := Cell N (State 1 [] r)
abbrev Label (N : Type*) (r : List A) := N ⊕ (Core N r ⊕ LiteralSuffix.Label r)

def raw (r : List A) (X : N) : Label N r := .inl X
def core {r : List A} (c : Core N r) : Label N r := .inr (.inl c)
def literal {r : List A} (X : LiteralSuffix.Label r) : Label N r := .inr (.inr X)
def anchor (r : List A) : LiteralSuffix.Label r := .inr ⟨0,Nat.zero_lt_succ _⟩

def block (a : A) : Block A 1 := ⟨[a],rfl⟩

theorem block_of_block (b : Block A 1) : ∃ a, block a=b := by
  rcases b with ⟨w,h⟩
  cases w with
  | nil => cases h
  | cons a w =>
    have hw : w=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst w
    exact ⟨a,rfl⟩

@[simp] theorem singletonBlocks_expand (u : List (Block A 1)) :
    singletonBlocks (expand u)=u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    obtain ⟨a,rfl⟩ := block_of_block b
    change block a :: singletonBlocks (expand u)=block a :: u
    rw [ih]

inductive Terminal (G : BinaryCFG N A) (r : List A) : Label N r → A → Prop
  | old {X a} : G.terminal X a → Terminal G r (raw r X) a
  | sliced {X a} : (sliceGrammar G 1 [] r).terminal X (block a) → Terminal G r (core X) a
  | text {X a} : (LiteralSuffix.grammar r).terminal X a → Terminal G r (literal X) a

inductive Single (G : BinaryCFG N A) (r : List A) : Label N r → Label N r → Prop
  | old {X Y} : G.single X Y → Single G r (raw r X) (raw r Y)
  | sliced {X Y} : (sliceGrammar G 1 [] r).single X Y → Single G r (core X) (core Y)
  | splitEmpty (X : N) : r=[] → Single G r (raw r X) (core (suffixCell X r))

inductive Pair (G : BinaryCFG N A) (r : List A) : Label N r → Label N r → Label N r → Prop
  | old {X Y Z} : G.pair X Y Z → Pair G r (raw r X) (raw r Y) (raw r Z)
  | sliced {X Y Z} : (sliceGrammar G 1 [] r).pair X Y Z → Pair G r (core X) (core Y) (core Z)
  | text {X Y Z} : (LiteralSuffix.grammar r).pair X Y Z →
      Pair G r (literal X) (literal Y) (literal Z)
  | split (X : N) : Pair G r (raw r X) (core (suffixCell X r)) (literal (anchor r))

def grammar (G : BinaryCFG N A) (r : List A) : BinaryCFG (Label N r) A where
  initial := {x | ∃ X ∈ G.initial, x=raw r X}
  terminal := Terminal G r
  single := Single G r
  pair := Pair G r

variable {G : BinaryCFG N A} {r : List A}

def embedRaw : {X : N} → G.Parse X → (grammar G r).Parse (raw r X)
  | _, .leaf h => .leaf (.old h)
  | _, .unit h p => .unit (.old h) (embedRaw p)
  | _, .fork h p q => .fork (.old h) (embedRaw p) (embedRaw q)

@[simp] theorem embedRaw_yield {X : N} (p : G.Parse X) :
    (embedRaw (r:=r) p).yield=p.yield := by
  induction p <;> simp [embedRaw,Parse.yield, *]

def embedContext {X : N} : {Y : N} → ParseContext G X Y →
    ParseContext (grammar G r) (raw r X)
      (raw r Y)
  | _, .hole => .hole
  | _, .unit h c => .unit (.old h) (embedContext c)
  | _, .left h c q => .left (.old h) (embedContext c) (embedRaw q)
  | _, .right h q c => .right (.old h) (embedRaw q) (embedContext c)

@[simp] theorem embedContext_prefix {X Y : N} (c : ParseContext G X Y) :
    (embedContext (r:=r) c).prefixWord=c.prefixWord := by
  induction c <;> simp [embedContext,ParseContext.prefixWord, *]

@[simp] theorem embedContext_suffix {X Y : N} (c : ParseContext G X Y) :
    (embedContext (r:=r) c).suffixWord=c.suffixWord := by
  induction c <;> simp [embedContext,ParseContext.suffixWord, *]

theorem embedCore {X : Core N r} (p : (sliceGrammar G 1 [] r).Parse X) :
    ∃ q : (grammar G r).Parse (core X), q.yield=expand p.yield := by
  induction p with
  | @leaf X b rule =>
    obtain ⟨a,rfl⟩ := block_of_block b
    exact ⟨.leaf (.sliced rule),rfl⟩
  | unit rule p ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨.unit (.sliced rule) q,hq⟩
  | fork rule p q ihp ihq =>
    obtain ⟨u,hu⟩ := ihp
    obtain ⟨v,hv⟩ := ihq
    exact ⟨.fork (.sliced rule) u v,by simp [Parse.yield,hu,hv,expand_append]⟩

theorem embedText {X : LiteralSuffix.Label r} (p : (LiteralSuffix.grammar r).Parse X) :
    ∃ q : (grammar G r).Parse (literal X), q.yield=p.yield := by
  induction p with
  | leaf rule => exact ⟨.leaf (.text rule),rfl⟩
  | unit rule => exact rule.elim
  | fork rule p q ihp ihq =>
    obtain ⟨u,hu⟩ := ihp
    obtain ⟨v,hv⟩ := ihq
    exact ⟨.fork (.text rule) u v,by simp [Parse.yield,hu,hv]⟩

def Projection (G : BinaryCFG N A) (r : List A) : Label N r → List A → Prop
  | .inl X, w => ∃ p : G.Parse X, p.yield=w
  | .inr (.inl X), w => ∃ p : (sliceGrammar G 1 [] r).Parse X, expand p.yield=w
  | .inr (.inr X), w => ∃ p : (LiteralSuffix.grammar r).Parse X, p.yield=w

theorem project {X : Label N r} (p : (grammar G r).Parse X) : Projection G r X p.yield := by
  induction p with
  | leaf rule =>
    cases rule with
    | old h => exact ⟨.leaf h,rfl⟩
    | sliced h => exact ⟨.leaf h,rfl⟩
    | text h => exact ⟨.leaf h,rfl⟩
  | unit rule p ih =>
    cases rule with
    | old h =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨.unit h q,hq⟩
    | sliced h =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨.unit h q,hq⟩
    | splitEmpty X hr =>
      obtain ⟨u,hu⟩ := ih
      have hc : u.yield=singletonBlocks p.yield := by rw [← hu,singletonBlocks_expand]
      obtain ⟨_,w,hw⟩ := (suffix_cell_iff G X p.yield r).mp ⟨u,hc⟩
      exact ⟨w,by simp [Parse.yield,hw,hr]⟩
  | fork rule p q ihp ihq =>
    cases rule with
    | old h =>
      obtain ⟨u,hu⟩ := ihp
      obtain ⟨v,hv⟩ := ihq
      exact ⟨.fork h u v,by simp [Parse.yield,hu,hv]⟩
    | sliced h =>
      obtain ⟨u,hu⟩ := ihp
      obtain ⟨v,hv⟩ := ihq
      exact ⟨.fork h u v,by simp [Parse.yield,expand_append,hu,hv]⟩
    | text h =>
      obtain ⟨u,hu⟩ := ihp
      obtain ⟨v,hv⟩ := ihq
      exact ⟨.fork h u v,by simp [Parse.yield,hu,hv]⟩
    | split X =>
      obtain ⟨u,hu⟩ := ihp
      obtain ⟨v,hv⟩ := ihq
      have hy : q.yield=r := by rw [← hv,LiteralSuffix.sound]; simp [anchor,LiteralSuffix.value]
      have hc : u.yield=singletonBlocks p.yield := by rw [← hu,singletonBlocks_expand]
      obtain ⟨_,w,hw⟩ := (suffix_cell_iff G X p.yield r).mp ⟨u,hc⟩
      exact ⟨w,by simp [Parse.yield,hw,hy]⟩

theorem language_eq (G : BinaryCFG N A) (r : List A) : (grammar G r).lang=G.lang := by
  ext w
  constructor
  · rintro ⟨_,⟨X,hX,rfl⟩,p,hp⟩
    obtain ⟨q,hq⟩ := project p
    exact ⟨X,hX,q,by rwa [hq]⟩
  · rintro ⟨X,hX,p,hp⟩
    exact ⟨raw r X,⟨X,hX,rfl⟩,embedRaw p,by simpa using hp⟩

theorem expose {X Y : N} (c : ParseContext G X Y) (p : G.Parse X)
    {v : List A} (hv : v ≠ []) (hp : p.yield=v++r) :
    ∃ d : ParseContext (grammar G r) (core (suffixCell X r)) (raw r Y),
      ∃ q : (grammar G r).Parse (core (suffixCell X r)),
        q.yield=v ∧ d.prefixWord=c.prefixWord ∧ d.suffixWord=r++c.suffixWord := by
  obtain ⟨u,hu⟩ := (suffix_cell_iff G X v r).mpr ⟨hv,p,hp⟩
  obtain ⟨q,hq⟩ := embedCore u
  have hq' : q.yield=v := by simp [hq,hu]
  have mark : ∃ d : ParseContext (grammar G r) (core (suffixCell X r)) (raw r X),
      d.prefixWord=[] ∧ d.suffixWord=r := by
    by_cases hr : r=[]
    · exact ⟨.unit (.splitEmpty X hr) .hole,rfl,hr.symm⟩
    · have hr' : r.drop 0 ≠ [] := by simpa using hr
      obtain ⟨t,ht⟩ := LiteralSuffix.complete (i:=⟨0,Nat.zero_lt_succ _⟩) hr'
      obtain ⟨k,hk⟩ := embedText (G:=G) t
      exact ⟨.left (.split X) .hole k,rfl,by simp [ParseContext.suffixWord,hk,ht]⟩
  obtain ⟨child,hleft,hright⟩ := mark
  let d := (embedContext c).compose child
  refine ⟨d,q,hq',?_,?_⟩
  · induction c <;> simp_all [d,ParseContext.compose,embedContext,ParseContext.prefixWord]
  · induction c <;> simp_all [d,ParseContext.compose,embedContext,ParseContext.suffixWord,
      List.append_assoc]

/-- Each productive auxiliary label also has an ordinary short yield.
This bound is independent of the lengths of the operand and context. -/
theorem hasShort [Fintype N] [Finite A] {E T : ℕ}
    (hr : r.length<E) (hT : 1≤T) (hshort : HasShort G T) :
    HasShort (grammar G r) (max (sliceBound 1 E (Fintype.card N) T) (max T E)) := by
  intro X p
  have h := project p
  cases X with
  | inl X =>
    obtain ⟨u,_⟩ := h
    obtain ⟨q,hq⟩ := hshort u
    exact ⟨embedRaw q,by simpa using hq.trans (le_max_of_le_right (le_max_left T E))⟩
  | inr X =>
    cases X with
    | inl X =>
      obtain ⟨u,_⟩ := h
      obtain ⟨q,hq⟩ := suffix_hasShort G r hr hT (fun w => chooseShort hshort w) u
      obtain ⟨v,hv⟩ := embedCore q
      refine ⟨v,?_⟩
      rw [hv,expand_length,Nat.mul_one]
      exact hq.trans (le_max_left ..)
    | inr X =>
      obtain ⟨u,_⟩ := h
      obtain ⟨q,hq⟩ := LiteralSuffix.hasShort r u
      obtain ⟨v,hv⟩ := embedText (G:=G) q
      refine ⟨v,?_⟩
      rw [hv]
      have hb : max 1 r.length≤E := max_le (by omega) hr.le
      exact hq.trans (hb.trans (le_max_of_le_right (le_max_right T E)))

end P11.FixedTyping.AlignedBlocks.SuffixAugment
