import P13.CompletionRunBoundaries

/-! Expose the gathered heads in the original shortest word, not
in the reset word in which the moves were performed. Opening a
run never changes the tested slot to which it belongs. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG.Record

variable {A S T : Type*} [Semigroup S] [Semigroup T]

def textTokens {h : ℕ} (w : Word A) : List (Token A h) := w.toList.map Token.letter

theorem textTokens_spelling {h : ℕ} (x : Tuple A h) (w : Word A) :
    spelling x (textTokens w)=w := by
  have he : ∀ cs : List A, spelling x (cs.map Token.letter)=FreeMonoid.ofList cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      change FreeMonoid.of a * spelling x (cs.map Token.letter)=_
      rw [ih]
      rfl
  exact (he w.toList).trans (FreeMonoid.ofList_toList w)

inductive OpenPiece {h : ℕ} (a : Tuple A h) (lift : Fin h → ℕ) : MarkedPiece A → Type _
  | keep (p : MarkedPiece A) : OpenPiece a lift p
  | head (i : Fin h) (e : ℕ) (fit : lift i≤e+1) : OpenPiece a lift (.run (a i) e)

def OpenPiece.tokens {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ} {p : MarkedPiece A} :
    OpenPiece a lift p → List (Token A h)
  | .keep p => textTokens p.word
  | .head i e _ => .hole i :: textTokens ((a i).val^(e+5-lift i))

theorem OpenPiece.tail_copies {h : ℕ} {lift : Fin h → ℕ} {i : Fin h}
    {e : ℕ} (hfit : lift i≤e+1) : 4≤e+5-lift i := by omega

theorem OpenPiece.spell {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ} {p : MarkedPiece A}
    (op : OpenPiece a lift p) :
    spelling (heads a lift) op.tokens=p.word := by
  cases op with
  | keep p => exact textTokens_spelling _ _
  | head i e fit =>
    change (a i).val^(lift i+1)*spelling (heads a lift)
      (textTokens ((a i).val^(e+5-lift i)))=(a i).val^(e+6)
    rw [textTokens_spelling,←pow_add]
    congr 1
    omega

inductive OpenPieces {h : ℕ} (a : Tuple A h) (lift : Fin h → ℕ) :
    List (MarkedPiece A) → Type _
  | nil : OpenPieces a lift []
  | cons {p ps} : OpenPiece a lift p → OpenPieces a lift ps → OpenPieces a lift (p::ps)

def OpenPieces.tokens {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ} :
    {ps : List (MarkedPiece A)} → OpenPieces a lift ps → List (Token A h)
  | _, .nil => []
  | _, .cons p ps => p.tokens++ps.tokens

theorem OpenPieces.spell {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ} {ps : List (MarkedPiece A)}
    (op : OpenPieces a lift ps) :
    spelling (heads a lift) op.tokens=runWords ps := by
  induction op with
  | nil => rfl
  | @cons p ps f fs ih =>
    change spelling (heads a lift) (f.tokens++fs.tokens)=p.word*runWords ps
    rw [spelling_append,f.spell,ih]

inductive OpenSegments {h : ℕ} (a : Tuple A h) (lift : Fin h → ℕ) :
    List (MarkedSegment A T) → Type _
  | nil : OpenSegments a lift []
  | letter (c : A) {ps} : OpenSegments a lift ps → OpenSegments a lift (.literal c::ps)
  | slot (B : Set T) {ps xs} :
      OpenPieces a lift ps → OpenSegments a lift xs → OpenSegments a lift (.slot B ps::xs)

def OpenSegments.recipe {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ} :
    {ps : List (MarkedSegment A T)} → OpenSegments a lift ps → List (Segment A T h)
  | _, .nil => []
  | _, .letter c ps => .literal c :: ps.recipe
  | _, .slot B p ps => .slot B p.tokens :: ps.recipe

omit [Semigroup T] in
theorem OpenSegments.atom {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ}
    {ps : List (MarkedSegment A T)} (op : OpenSegments a lift ps) :
    op.recipe.map Segment.atom=ps.map MarkedSegment.atom := by
  induction op with
  | nil => rfl
  | letter c _ ih => exact congrArg (Atom.letter c :: ·) ih
  | slot B _ _ ih => exact congrArg (Atom.slot B :: ·) ih

omit [Semigroup T] in
theorem OpenSegments.spell {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ}
    {ps : List (MarkedSegment A T)} (op : OpenSegments a lift ps) :
    spelling (heads a lift) (op.recipe.flatMap Segment.tokens)=markedWord ps := by
  induction op with
  | nil => rfl
  | letter c _ ih =>
    simp only [recipe,List.flatMap_cons,Segment.tokens,spelling_append]
    change FreeMonoid.of c*spelling (heads a lift) _=FreeMonoid.of c*markedWord _
    rw [ih]
  | slot B f fs ih =>
    simp only [recipe,List.flatMap_cons,Segment.tokens,spelling_append,f.spell,ih]
    rfl

theorem OpenSegments.valid {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ}
    {ps : List (MarkedSegment A T)} (op : OpenSegments a lift ps) (s : PosWord A →ₙ* S)
    (t : PosWord A →ₙ* T) (D : ℕ) (hOK : ∀ p∈ps, p.OK s t D) :
    ∀ z∈op.recipe, z.valid t (heads a lift) := by
  induction op with
  | nil => simp [recipe]
  | letter c f ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · trivial
    · exact ih (fun p hp => hOK p (List.mem_cons_of_mem _ hp)) z hz
  | @slot B ps xs f fs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · change passes t B (spelling (heads a lift) f.tokens)
      rw [f.spell]
      exact (hOK (.slot B ps) List.mem_cons_self).1
    · exact ih (fun p hp => hOK p (List.mem_cons_of_mem _ hp)) z hz

/-- A trace of selected runs produces a checked recipe for the
original slots. Only the ordered-context equality remains to be
supplied by the global layout of distinct chosen heads. -/
def OpenSegments.occurrence {h : ℕ} {a : Tuple A h} {lift : Fin h → ℕ}
    {ps : List (MarkedSegment A T)} (op : OpenSegments a lift ps) (s : PosWord A →ₙ* S)
    (t : PosWord A →ₙ* T) (D : ℕ) (hOK : ∀ p∈ps, p.OK s t D)
    (E : TupleContext A h) (aligned : op.recipe.flatMap Segment.tokens=contextTokens E) :
    Occurrence t (ps.map MarkedSegment.atom) (markedWord ps) (heads a lift) where
  context := E
  recipe := op.recipe
  pattern := op.atom
  aligned := aligned
  fills := (tokens_spell_fill E _).symm.trans ((congrArg (spelling (heads a lift)) aligned).symm.trans op.spell)
  valid := op.valid s t D hOK

end P13.Completion
