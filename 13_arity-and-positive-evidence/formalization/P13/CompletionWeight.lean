import P13.TupleContext

/-! Paper 13, Lemma 4.1: independently tested slots survive typed
replacement in a shortest completion. A literal-token alignment
certifies that each hole lies inside a slot, even with adjacent slots. -/
namespace P13

open P11.FixedTyping

namespace TupleContext

variable {A : Type*} {d : ℕ}

private theorem length_prod (ws : List (Word A)) :
    ws.prod.length=(ws.map FreeMonoid.length).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.prod_cons,FreeMonoid.length_mul,List.map_cons,List.sum_cons,ih]

private theorem sum_add (d : ℕ) (f g : Fin d → ℕ) :
    (List.ofFn fun i => f i+g i).sum=(List.ofFn f).sum+(List.ofFn g).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    rw [ih]
    omega

def afterHole (E : TupleContext A d) (i : Fin d) : Word A :=
  if h : i.val<d-1 then (E.gaps ⟨i.val,h⟩).val else 1

def exteriorLength (E : TupleContext A d) : ℕ :=
  E.left.length + (List.ofFn fun i => (E.afterHole i).length).sum + E.right.length

theorem length_fill (E : TupleContext A d) (x : Tuple A d) :
    (E.fill x).length=exteriorLength E+totalLength x := by
  simp only [fill,FreeMonoid.length_mul,length_prod,List.map_ofFn,Function.comp_def,
    exteriorLength,afterHole,totalLength]
  rw [sum_add]
  omega

end TupleContext

namespace Completion

open TupleContext

inductive Token (A : Type*) (d : ℕ) where
  | letter (a : A)
  | hole (i : Fin d)

inductive Atom (A T : Type*) where
  | letter (a : A)
  | slot (test : Set T)

inductive Segment (A T : Type*) (d : ℕ) where
  | literal (a : A)
  | slot (test : Set T) (content : List (Token A d))

variable {A S T : Type*} [Semigroup S] [Semigroup T] {d : ℕ}

def Token.at (x : Tuple A d) : Token A d → Word A
  | .letter a => FreeMonoid.of a
  | .hole i => (x i).val

def spelling (x : Tuple A d) (tokens : List (Token A d)) : Word A :=
  (tokens.map (Token.at x)).prod

theorem spelling_append (x : Tuple A d) (p q : List (Token A d)) :
    spelling x (p++q)=spelling x p*spelling x q := by
  simp only [spelling,List.map_append,List.prod_append]

private theorem spelling_letters (x : Tuple A d) (letters : List A) :
    spelling x (letters.map Token.letter)=FreeMonoid.ofList letters := by
  induction letters with
  | nil => rfl
  | cons a as ih =>
    change FreeMonoid.of a * spelling x (as.map Token.letter) = FreeMonoid.ofList (a::as)
    rw [ih]
    rfl

theorem spelling_flatten (x : Tuple A d) (ps : List (List (Token A d))) :
    spelling x ps.flatten=(ps.map (spelling x)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.flatten_cons,spelling_append,List.map_cons,List.prod_cons,ih]

/-- Expand static context material letter by letter. This permits a
slot boundary to split a context gap but not a component. -/
def contextTokens (E : TupleContext A d) : List (Token A d) :=
  E.left.toList.map Token.letter ++
    (List.ofFn fun i : Fin d => Token.hole i :: (E.afterHole i).toList.map Token.letter).flatten ++
    E.right.toList.map Token.letter

private theorem spelling_hole_then (x : Tuple A d) (i : Fin d) (w : Word A) :
    spelling x (Token.hole i :: w.toList.map Token.letter)=(x i).val*w := by
  change (x i).val*spelling x (w.toList.map Token.letter) = _
  rw [spelling_letters,FreeMonoid.ofList_toList]

theorem tokens_spell_fill (E : TupleContext A d) (x : Tuple A d) :
    spelling x (contextTokens E)=E.fill x := by
  simp only [contextTokens,spelling_append,spelling_flatten,spelling_letters,
    FreeMonoid.ofList_toList,List.map_ofFn,Function.comp_def,spelling_hole_then,fill,afterHole]

/-- Equality of observer types is preserved by filling any token list,
including a single slot. -/
theorem spelling_type (t : PosWord A →ₙ* T) {x y : Tuple A d}
    (h : type t x=type t y) (ps : List (Token A d)) :
    extendTyping t (spelling x ps)=extendTyping t (spelling y ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change extendTyping t (p.at x * spelling x ps) = extendTyping t (p.at y * spelling y ps)
    rw [map_mul,map_mul,ih]
    cases p with
    | letter a => rfl
    | hole i =>
      have he : t (x i)=t (y i) := congrFun h i
      simp only [Token.at,extendTyping_pos,he]

def passes (t : PosWord A →ₙ* T) (B : Set T) (w : Word A) : Prop :=
  ∃ v : PosWord A, v.val=w ∧ t v∈B

theorem passes_of_same_type (t : PosWord A →ₙ* T) {B : Set T}
    {w u : Word A} (ht : extendTyping t w=extendTyping t u) :
    passes t B w → passes t B u := by
  rintro ⟨v,rfl,hv⟩
  rw [extendTyping_pos] at ht
  have hn : u≠1 := by
    intro he
    rw [he,map_one] at ht
    exact WithOne.coe_ne_one ht
  let z : PosWord A := ⟨u,hn⟩
  change (t v : WithOne T) = extendTyping t z.val at ht
  rw [extendTyping_pos] at ht
  exact ⟨z,rfl,Option.some.inj ht ▸ hv⟩

inductive Realizes (t : PosWord A →ₙ* T) : List (Atom A T) → Word A → Prop
  | nil : Realizes t [] 1
  | letter (a : A) {p : List (Atom A T)} {r : Word A} :
      Realizes t p r → Realizes t (.letter a::p) (FreeMonoid.of a*r)
  | slot (B : Set T) (v : PosWord A) {p : List (Atom A T)} {r : Word A} :
      t v∈B → Realizes t p r → Realizes t (.slot B::p) (v.val*r)

theorem Realizes.positive {t : PosWord A →ₙ* T} {p : List (Atom A T)} {w : Word A}
    (h : Realizes t p w) (hne : p≠[]) : w≠1 := by
  cases h with
  | nil => exact (hne rfl).elim
  | letter a =>
    intro he
    have hl := congrArg FreeMonoid.length he
    simp only [FreeMonoid.length_mul,FreeMonoid.length_of,FreeMonoid.length_one] at hl
    omega
  | slot B v =>
    intro he
    have hl := congrArg FreeMonoid.length he
    simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    exact v.property (FreeMonoid.length_eq_zero.mp (by omega))

def Segment.atom : Segment A T d → Atom A T
  | .literal a => .letter a
  | .slot B _ => .slot B

def Segment.tokens : Segment A T d → List (Token A d)
  | .literal a => [.letter a]
  | .slot _ ps => ps

def Segment.valid (t : PosWord A →ₙ* T) (x : Tuple A d) : Segment A T d → Prop
  | .literal _ => True
  | .slot B ps => passes t B (spelling x ps)

theorem Segment.valid_transfer (t : PosWord A →ₙ* T) {x y : Tuple A d}
    (h : type t x=type t y) (z : Segment A T d) :
    z.valid t x → z.valid t y := by
  cases z with
  | literal => exact id
  | slot B ps => exact passes_of_same_type t (spelling_type t h ps)

theorem recipe_realizes (t : PosWord A →ₙ* T) (x : Tuple A d) (ps : List (Segment A T d))
    (ok : ∀ q∈ps, q.valid t x) :
    Realizes t (ps.map Segment.atom) (spelling x (ps.flatMap Segment.tokens)) := by
  induction ps with
  | nil => exact .nil
  | cons q ps ih =>
    rw [List.map_cons,List.flatMap_cons,spelling_append]
    have ht := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    have hq := ok q List.mem_cons_self
    cases q with
    | literal a => exact .letter a ht
    | slot B xs =>
      obtain ⟨v,hv,hB⟩ := hq
      change Realizes t (.slot B::ps.map Segment.atom)
        (spelling x xs * spelling x (ps.flatMap Segment.tokens))
      rw [←hv]
      exact .slot B v hB ht

/-- Two occurrences in the same completion may have different slot
factorizations. The equality of token lists enforces that no
component crosses a slot boundary or covers a literal in the pattern. -/
structure Occurrence (t : PosWord A →ₙ* T) (p : List (Atom A T)) (w : Word A)
    (x : Tuple A d) where
  context : TupleContext A d
  recipe : List (Segment A T d)
  pattern : recipe.map Segment.atom=p
  aligned : recipe.flatMap Segment.tokens=contextTokens context
  fills : context.fill x=w
  valid : ∀ q∈recipe, q.valid t x

theorem Occurrence.replacement_realizes {t : PosWord A →ₙ* T}
    {p : List (Atom A T)} {w : Word A} {x y : Tuple A d}
    (occ : Occurrence t p w x) (h : type t x=type t y) :
    Realizes t p (occ.context.fill y) := by
  have hh := recipe_realizes t y occ.recipe
    (fun q hq => q.valid_transfer t h (occ.valid q hq))
  rw [occ.pattern,occ.aligned,tokens_spell_fill] at hh
  exact hh

def Shortest (t : PosWord A →ₙ* T) (L : Set (Word A))
    (p : List (Atom A T)) (w : Word A) : Prop :=
  w≠1 ∧ w∈L ∧ Realizes t p w ∧
    ∀ u : Word A, u≠1 → u∈L → Realizes t p u → w.length≤u.length

private theorem weight_le_of_replacement {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T}
    {L : Set (Word A)} {p : List (Atom A T)} {w : Word A} {x y : Tuple A d}
    (hW : Shortest t L p w) (occ : Occurrence t p w x)
    (ht : type t x=type t y) (hd : typedEquiv s L x y) :
    totalLength x≤totalLength y := by
  have hne : p≠[] := by
    rintro rfl
    have hh := hW.2.2.1
    cases hh
    exact hW.1 rfl
  have hy := occ.replacement_realizes ht
  have hL : occ.context.accepts L x := by simpa only [accepts,occ.fills] using hW.2.1
  have hyL := (accept_of_equiv hd occ.context).mp hL
  have hle := hW.2.2.2 _ (hy.positive hne) hyL hy
  have hh := (congrArg FreeMonoid.length occ.fills).le.trans hle
  simp only [length_fill] at hh
  exact Nat.le_of_add_le_add_left hh

/-- Lemma 4.1, for a positive shortest completion of an independent
pattern. The *witness* common context is only assumed to accept both
tuples in L; it need not pass a single independent test. -/
theorem context_determines_weight {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T}
    {L : Set (Word A)} {p : List (Atom A T)} {w : Word A} {x y : Tuple A d} {upper : ℕ}
    (hSub : SubUpTo s L upper) (hd : 0<d) (hle : d≤upper)
    (hW : Shortest t L p w) (ox : Occurrence t p w x) (oy : Occurrence t p w y)
    (hs : type s x=type s y) (ht : type t x=type t y)
    (share : ∃ F : TupleContext A d, F.accepts L x ∧ F.accepts L y) :
    totalLength x=totalLength y := by
  have he := hSub d hd hle hs share
  exact Nat.le_antisymm (weight_le_of_replacement hW ox ht he)
    (weight_le_of_replacement hW oy ht.symm ⟨he.1.symm,he.2.symm⟩)

end Completion
end P13
