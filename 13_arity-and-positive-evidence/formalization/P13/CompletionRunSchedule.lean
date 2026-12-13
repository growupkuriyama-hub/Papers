import P13.CompletionCatalogueOpening

/-! One common schedule for all reset stages. Untouched pieces are
frozen. Touched pieces are catalogue positions. Splitting the
schedule into a prefix and following gaps uses no stage data. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG
variable {A T : Type*} {d : ℕ}

inductive RunEvent (x : Tuple A d) where
  | frozen (w : Word A)
  | live (r : TouchedRun x)

def RunEvent.tape {x : Tuple A d} : RunEvent x → Row A d
  | .frozen w => textTokens w
  | .live r => r.leading.row++r.interior++r.trailing.row

def RunEvent.play {x : Tuple A d} (f : TouchedRun x → Word A) : RunEvent x → Word A
  | .frozen w => w
  | .live r => f r

def eventsWord {x : Tuple A d} (f : TouchedRun x → Word A) (s : List (RunEvent x)) : Word A :=
  (s.map (RunEvent.play f)).prod

def TouchedRun.raw {x : Tuple A d} (r : TouchedRun x) (y : Tuple A d) : Word A :=
  r.block.val^4 * spelling y r.interior * r.block.val

theorem RunEvent.play_tape {x : Tuple A d} (e : RunEvent x) (y : Tuple A d) :
    (e.play (·.raw y))=spelling y e.tape := by
  cases e with
  | frozen w => exact (textTokens_spelling _ _).symm
  | live r =>
    simp only [play,tape,TouchedRun.raw,spelling_append,r.leading.spells_everywhere,r.trailing.spells_everywhere]

theorem eventsWord_tape {x : Tuple A d} (s : List (RunEvent x)) (y : Tuple A d) :
    eventsWord (·.raw y) s=spelling y (s.flatMap RunEvent.tape) := by
  induction s with
  | nil => rfl
  | cons s ss ih =>
    change s.play (·.raw y)*eventsWord (·.raw y) ss=spelling y (s.tape++ss.flatMap RunEvent.tape)
    rw [spelling_append,s.play_tape,ih]

def PieceTape.events {x : Tuple A d} {p : MarkedPiece A} : PieceTape x p → List (RunEvent x)
  | @PieceTape.fixed _ _ _ w _ => [.frozen w]
  | @PieceTape.run _ _ _ a e l mid he r =>
    if h : headIds mid=[] then [.frozen (a.val^(e+6))] else [.live ⟨a,e,l,mid,he,r,h⟩]

def PiecesTape.events {x : Tuple A d} : {ps : List (MarkedPiece A)} → PiecesTape x ps → List (RunEvent x)
  | _,.nil => []
  | _,.cons p ps => p.events++ps.events

def SegmentsTape.events {x : Tuple A d} :
    {ps : List (MarkedSegment A T)} → SegmentsTape x ps → List (RunEvent x)
  | _,.nil => []
  | _,@SegmentsTape.letter _ _ _ _ c _ _ ps => .frozen (FreeMonoid.of c)::ps.events
  | _,.slot p ps => p.events++ps.events

private theorem PieceTape.flat_events {x : Tuple A d} {p : MarkedPiece A} (P : PieceTape x p) :
    P.events.flatMap RunEvent.tape=P.rows.flatten := by
  cases P with
  | fixed w =>
    simp only [events,List.flatMap_cons,List.flatMap_nil,List.append_nil,RunEvent.tape,
      rows,List.flatten_cons,List.flatten_nil,w.row_text]
  | @run a e l mid he r =>
    by_cases h : headIds mid=[]
    · have ht : (PieceTape.run l mid he r).touched=false := by simp [PieceTape.touched,h]
      let P : ProtectedTape x ((MarkedPiece.run a e).word) :=
        ⟨(PieceTape.run l mid he r).rows.flatten,(PieceTape.run l mid he r).untouched_spells ht x,
          (PieceTape.run l mid he r).untouched_noComponent ht⟩
      simpa only [events,h,dif_pos,List.flatMap_cons,List.flatMap_nil,List.append_nil,RunEvent.tape]
        using P.row_text.symm
    · simp only [events,dif_neg h,List.flatMap_cons,List.flatMap_nil,List.append_nil,RunEvent.tape,
        rows,List.flatten_cons,List.flatten_nil,List.append_assoc]

theorem PiecesTape.flat_events {x : Tuple A d} {ps : List (MarkedPiece A)} (P : PiecesTape x ps) :
    P.events.flatMap RunEvent.tape=P.rows.flatten := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [events,List.flatMap_append,p.flat_events,ih,rows,List.flatten_append]

theorem SegmentsTape.flat_events {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) : P.events.flatMap RunEvent.tape=P.rows.flatten := by
  induction P with
  | nil => rfl
  | letter p ps ih =>
    simp only [events,List.flatMap_cons,RunEvent.tape,rows,List.flatten_cons,ih,p.row_text]
  | slot p ps ih =>
    rw [events,List.flatMap_append,p.flat_events,ih,rows,List.flatten_append]

def RunEvent.selected {x : Tuple A d} : RunEvent x → Option (TouchedRun x)
  | .frozen _ => none
  | .live r => some r

private theorem PieceTape.event_ids {x : Tuple A d} {p : MarkedPiece A} (P : PieceTape x p) :
    P.events.filterMap RunEvent.selected=P.selected := by
  cases P with
  | fixed w => rfl
  | run l mid he t =>
    by_cases hm : headIds mid=[] <;> simp [events,selected,RunEvent.selected,hm]

private theorem PiecesTape.event_ids {x : Tuple A d} {ps : List (MarkedPiece A)} (P : PiecesTape x ps) :
    P.events.filterMap RunEvent.selected=P.selected := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [events,List.filterMap_append,p.event_ids,ih,selected]

theorem SegmentsTape.event_ids {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) : P.events.filterMap RunEvent.selected=P.selected := by
  induction P with
  | nil => rfl
  | letter p ps ih => exact ih
  | slot p ps ih =>
    rw [events,List.filterMap_append,p.event_ids,ih,selected]

def foldSchedule {x : Tuple A d} :
    List (RunEvent x) → Word A × List (TouchedRun x × Word A)
  | [] => (1,[])
  | .frozen w::ps => (w*(foldSchedule ps).1,(foldSchedule ps).2)
  | .live r::ps => (1,(r,(foldSchedule ps).1)::(foldSchedule ps).2)

theorem foldSchedule_ids {x : Tuple A d} (s : List (RunEvent x)) :
    (foldSchedule s).2.map Prod.fst=s.filterMap RunEvent.selected := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | frozen w => exact ih
    | live r => exact congrArg (r::·) ih

theorem foldSchedule_word {x : Tuple A d} (s : List (RunEvent x)) (eval : TouchedRun x → Word A) :
    eventsWord eval s=(foldSchedule s).1*((foldSchedule s).2.map fun p => eval p.1*p.2).prod := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    change p.play eval*eventsWord eval ps=_
    rw [ih]
    cases p <;> simp only [foldSchedule,RunEvent.play,List.map_cons,List.prod_cons,one_mul,mul_assoc]

/-- Exact checked input for the stage-independent common frame. -/
theorem SegmentsTape.common_schedule {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) (y : Tuple A d) :
    let F := foldSchedule P.events
    F.2.map Prod.fst=P.selected ∧
      spelling y P.rows.flatten=F.1*(F.2.map fun p => p.1.raw y*p.2).prod := by
  dsimp only
  refine ⟨(foldSchedule_ids _).trans P.event_ids,?_⟩
  rw [←P.flat_events,←eventsWord_tape,foldSchedule_word]

end P13.Completion
