import P13.CompletionResidueTuple

/-! Recover the ordered slot and run identities from the common flat
split of the original tape. Protected pieces retain no component
holes, including when their original word was empty. -/
namespace P13.Completion

open P11.FixedTyping
variable {A T : Type*} {d : ℕ}

abbrev Row (A : Type*) (d : ℕ) := List (Token A d)

def NoComponent (r : Row A d) : Prop := ∀ j, Token.hole j∉r

theorem spelling_no_component {r : Row A d} (h : NoComponent r) (x y : Tuple A d) :
    spelling x r=spelling y r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ht : NoComponent r := fun j hj => h j (List.mem_cons_of_mem a hj)
    cases a with
    | letter c =>
      change FreeMonoid.of c*spelling x r=FreeMonoid.of c*spelling y r
      rw [ih ht]
    | hole i => exact (h i List.mem_cons_self).elim

structure ProtectedTape (x : Tuple A d) (w : Word A) where
  row : Row A d
  spells : spelling x row=w
  noHoles : NoComponent row

theorem ProtectedTape.spells_everywhere {x : Tuple A d} {w : Word A}
    (P : ProtectedTape x w) (y : Tuple A d) : spelling y P.row=w :=
  (spelling_no_component P.noHoles y x).trans P.spells

inductive PieceTape (x : Tuple A d) : MarkedPiece A → Type _
  | fixed {w} : ProtectedTape x w → PieceTape x (.fixed w)
  | run {a : PosWord A} {n : ℕ} :
      ProtectedTape x (a.val^4) → (mid : Row A d) →
      spelling x mid=a.val^(n+1) → ProtectedTape x a.val → PieceTape x (.run a n)

def PieceTape.rows {x : Tuple A d} {p : MarkedPiece A} : PieceTape x p → List (Row A d)
  | .fixed w => [w.row]
  | .run p r _ q => [p.row,r,q.row]

theorem PieceTape.spells_original {x : Tuple A d} {p : MarkedPiece A} (P : PieceTape x p) :
    (P.rows.map (spelling x)).prod=p.word := by
  cases P with
  | fixed w => simp only [rows,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,MarkedPiece.word,w.spells]
  | run p r hr q =>
    rw [←MarkedPiece.expand_word]
    simp only [rows,List.map_cons,List.map_nil,MarkedPiece.pieces,p.spells,hr,q.spells]

inductive PiecesTape (x : Tuple A d) : List (MarkedPiece A) → Type _
  | nil : PiecesTape x []
  | cons {p ps} : PieceTape x p → PiecesTape x ps → PiecesTape x (p::ps)

def PiecesTape.rows {x : Tuple A d} :
    {ps : List (MarkedPiece A)} → PiecesTape x ps → List (Row A d)
  | _, .nil => []
  | _, .cons p ps => p.rows++ps.rows

inductive SegmentsTape (x : Tuple A d) : List (MarkedSegment A T) → Type _
  | nil : SegmentsTape x []
  | letter {c ps} : ProtectedTape x (FreeMonoid.of c) → SegmentsTape x ps →
      SegmentsTape x (.literal c::ps)
  | slot {B ps qs} : PiecesTape x ps → SegmentsTape x qs → SegmentsTape x (.slot B ps::qs)

def SegmentsTape.rows {x : Tuple A d} :
    {ps : List (MarkedSegment A T)} → SegmentsTape x ps → List (Row A d)
  | _, .nil => []
  | _, .letter p ps => p.row::ps.rows
  | _, .slot p ps => p.rows++ps.rows

private theorem consume_head {x : Tuple A d} {p : Flagged A} {ps : List (Flagged A)}
    {rs : List (Row A d)} (h : RunRows x (p::ps) rs) (k : ProtectedRows (p::ps) rs) :
    ∃ head tail, rs=head::tail ∧ spelling x head=p.2 ∧
      (p.1=true → NoComponent head) ∧ RunRows x ps tail ∧ ProtectedRows ps tail := by
  cases h with
  | @cons _ _ r r' spell tail =>
    cases k with
    | cons hm ht => exact ⟨_,_,rfl,spell,hm,tail,ht⟩

private theorem consume_piece {x : Tuple A d} (p : MarkedPiece A) {ps : List (Flagged A)}
    {rs : List (Row A d)} (h : RunRows x (p.pieces++ps) rs) (k : ProtectedRows (p.pieces++ps) rs) :
    ∃ (P : PieceTape x p) (tail : List (Row A d)), rs=P.rows++tail ∧ RunRows x ps tail ∧ ProtectedRows ps tail := by
  cases p with
  | fixed w =>
    obtain ⟨r,tail,hR,hs,hN,hx,hp⟩ := consume_head h k
    exact ⟨.fixed ⟨r,hs,hN rfl⟩,tail,hR,hx,hp⟩
  | run a n =>
    obtain ⟨r,tail,hR,hs,hN,hx,hp⟩ := consume_head h k
    obtain ⟨mid,tail',hR',hs',_,hx',hp'⟩ := consume_head hx hp
    obtain ⟨q,tail'',hR'',hs'',hN'',hx'',hp''⟩ := consume_head hx' hp'
    refine ⟨.run ⟨r,hs,hN rfl⟩ mid hs' ⟨q,hs'',hN'' rfl⟩,tail'',?_,hx'',hp''⟩
    rw [hR,hR',hR'']
    rfl

private theorem consume_pieces {x : Tuple A d} (pieces : List (MarkedPiece A))
    {ps : List (Flagged A)} {rs : List (Row A d)}
    (h : RunRows x ((pieces.flatMap MarkedPiece.pieces)++ps) rs)
    (k : ProtectedRows ((pieces.flatMap MarkedPiece.pieces)++ps) rs) :
    ∃ (P : PiecesTape x pieces) (tail : List (Row A d)), rs=P.rows++tail ∧ RunRows x ps tail ∧ ProtectedRows ps tail := by
  induction pieces generalizing rs with
  | nil => exact ⟨.nil,rs,rfl,h,k⟩
  | cons p pieces ih =>
    rw [List.flatMap_cons,List.append_assoc] at h k
    obtain ⟨u,tail,hr,hx,hp⟩ := consume_piece p h k
    obtain ⟨us,tail',hr',hx',hp'⟩ := ih hx hp
    exact ⟨.cons u us,tail',by rw [hr,hr',PiecesTape.rows,List.append_assoc],hx',hp'⟩

theorem group_segments {x : Tuple A d} (segments : List (MarkedSegment A T)) {rs : List (Row A d)}
    (h : RunRows x (segments.flatMap MarkedSegment.pieces) rs)
    (k : ProtectedRows (segments.flatMap MarkedSegment.pieces) rs) :
    ∃ P : SegmentsTape x segments, P.rows=rs := by
  induction segments generalizing rs with
  | nil => cases h; exact ⟨.nil,rfl⟩
  | cons s segments ih =>
    rw [List.flatMap_cons] at h k
    cases s with
    | literal c =>
      obtain ⟨r,tail,hr,hs,hn,hx,hp⟩ := consume_head h k
      obtain ⟨P,hP⟩ := ih hx hp
      exact ⟨.letter ⟨r,hs,hn rfl⟩ P,by rw [SegmentsTape.rows,hP,hr]⟩
    | slot B ps =>
      obtain ⟨u,tail,hr,hx,hp⟩ := consume_pieces ps h k
      obtain ⟨P,hP⟩ := ih hx hp
      exact ⟨.slot u P,by rw [SegmentsTape.rows,hP,hr]⟩

theorem group_marked_tape {x : Tuple A d} (ps : List (MarkedSegment A T))
    (tape : Row A d) (he : markedWord ps=spelling x tape)
    (avoids : ∀ k, ProtectedAt (ps.flatMap MarkedSegment.pieces) k →
      P13.MCFG.TreeFrame.AvoidsMark x k tape) :
    ∃ P : SegmentsTape x ps, P.rows.flatten=tape := by
  obtain ⟨rows,hr,h,k⟩ := split_marked_tape_protected x ps tape he avoids
  obtain ⟨P,hP⟩ := group_segments ps h k
  exact ⟨P,by rw [hP,hr]⟩


theorem noComponent_iff_ids_nil {row : Row A d} : NoComponent row ↔ headIds row=[] := by
  induction row with
  | nil => simp [NoComponent,headIds]
  | cons a tail ih =>
    cases a with
    | letter c =>
      rw [headIds,←ih]
      constructor
      · exact fun h i hi => h i (List.mem_cons_of_mem _ hi)
      · intro h i hi
        rcases List.mem_cons.mp hi with he | ht
        · cases he
        · exact h i ht
    | hole j =>
      constructor
      · intro h
        exact (h j List.mem_cons_self).elim
      · intro h
        cases h

theorem ProtectedTape.row_text {x : Tuple A d} {w : Word A} (P : ProtectedTape x w) :
    P.row=textTokens w := by
  have go (ps : Row A d) (h : NoComponent ps) : ps=textTokens (spelling x ps) := by
    induction ps with
    | nil => rfl
    | cons a tail ih =>
      have ht : NoComponent tail := fun j hj => h j (List.mem_cons_of_mem a hj)
      cases a with
      | letter c =>
        change Token.letter c::tail=textTokens (FreeMonoid.of c*spelling x tail)
        have he : textTokens (h:=d) (FreeMonoid.of c*spelling x tail)=
            Token.letter c::textTokens (spelling x tail) := by
          rw [textTokens,FreeMonoid.toList_mul]
          rfl
        rw [he]
        exact congrArg (Token.letter c :: ·) (ih ht)
      | hole j => exact (h j List.mem_cons_self).elim
  exact (go P.row P.noHoles).trans (congrArg textTokens P.spells)

def PieceTape.touched {x : Tuple A d} {p : MarkedPiece A} : PieceTape x p → Bool
  | .fixed _ => false
  | .run _ r _ _ => !(headIds r).isEmpty

theorem PieceTape.untouched_noComponent {x : Tuple A d} {p : MarkedPiece A}
    (P : PieceTape x p) (h : P.touched=false) : NoComponent P.rows.flatten := by
  cases P with
  | fixed w =>
    simpa only [rows,List.flatten_cons,List.flatten_nil,List.append_nil] using w.noHoles
  | run l mid hm r =>
    rw [noComponent_iff_ids_nil]
    have hmid : headIds mid=[] := by
      cases he : headIds mid with
      | nil => rfl
      | cons a hs => simp [touched,he] at h
    have hl := noComponent_iff_ids_nil.mp l.noHoles
    have hr := noComponent_iff_ids_nil.mp r.noHoles
    simp only [rows,List.flatten_cons,List.flatten_nil,List.append_nil,headIds_append,hl,hmid,hr,
      List.nil_append]

theorem PieceTape.untouched_spells {x : Tuple A d} {p : MarkedPiece A}
    (P : PieceTape x p) (h : P.touched=false) (y : Tuple A d) :
    spelling y P.rows.flatten=p.word := by
  rw [spelling_no_component (P.untouched_noComponent h) y x,spelling_flatten,P.spells_original]

end P13.Completion
