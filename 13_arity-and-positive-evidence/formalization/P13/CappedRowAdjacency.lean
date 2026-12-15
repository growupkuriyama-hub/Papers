import P13.CappedRowAlignment

/-! The core row rewrite does not create new neighboring variable slots:
a nonempty literal gap still contains a retained letter. -/
namespace P13.MCFG.CappedRowAlignment

variable {A : Type} {r : ℕ} {ar : Fin r → ℕ}

def adjacent (last : Option (Var ar)) : List (Symbol A ar) → List (Var ar × Var ar)
  | [] => []
  | .inl _ :: xs => adjacent none xs
  | .inr v :: xs => last.toList.map (fun u => (u,v)) ++ adjacent (some v) xs

private theorem adjacent_lits (last : Option (Var ar)) (w : List A) (xs : List (Symbol A ar)) :
    adjacent last (w.map Sum.inl ++ xs) = adjacent (if w.isEmpty then last else none) xs := by
  induction w generalizing last with
  | nil => rfl
  | cons a w ih =>
    change adjacent none (w.map Sum.inl ++ xs) = adjacent none xs
    rw [ih]
    split <;> rfl

private def longRow (h : Word A) (vs : List (Var ar × Word A)) : List (Symbol A ar) :=
  LiteralBlocks.decode ⟨h,vs⟩

private def shortRow (h : Word A) (vs : List (Var ar × Word A)) : List (Symbol A ar) :=
  (before h vs).flatMap (fun (w,v) => w.head?.toList.map Sum.inl ++ [Sum.inr v]) ++
    (trailing h vs).getLast?.toList.map Sum.inl

private theorem short_adjacent (h : Word A) (vs : List (Var ar × Word A))
    (last : Option (Var ar)) :
    adjacent last (shortRow h vs) = adjacent last (longRow h vs) := by
  induction vs generalizing h last with
  | nil =>
    simp only [shortRow,before,List.flatMap_nil,List.nil_append,trailing,longRow,LiteralBlocks.decode,
      List.flatMap_nil,List.append_nil]
    have hh (w : List A) : adjacent last (w.map Sum.inl) = [] := by
      simpa using (adjacent_lits last w []).trans (show adjacent _ [] = [] from rfl)
    rw [hh,hh]
  | cons x xs ih =>
    obtain ⟨v,w⟩ := x
    have hs : shortRow h ((v,w)::xs) =
        h.toList.head?.toList.map Sum.inl ++ Sum.inr v :: shortRow w xs := by
      simp only [shortRow,before,trailing,List.flatMap_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    have hl : longRow h ((v,w)::xs) =
        h.toList.map Sum.inl ++ Sum.inr v :: longRow w xs := rfl
    rw [hs,hl,adjacent_lits,adjacent_lits]
    have he : h.toList.head?.toList.isEmpty = h.toList.isEmpty := by
      cases h.toList <;> rfl
    rw [he]
    simp only [adjacent,ih]

theorem core_adjacent (row : List (Symbol A ar)) :
    adjacent none (core row) = adjacent none row := by
  have h := LiteralBlocks.decode_encode row
  unfold core
  dsimp only
  split
  · rename_i hvs
    have hs : (LiteralBlocks.encode row).following = [] := List.isEmpty_iff.mp hvs
    rw [←h,LiteralBlocks.decode,hs,List.flatMap_nil,List.append_nil]
    have hh (w : List A) : adjacent (ar:=ar) none (w.map Sum.inl) = [] := by
      simpa using (adjacent_lits (ar:=ar) none w []).trans (show adjacent _ [] = [] from rfl)
    rw [hh,hh]
  · change adjacent none (shortRow (LiteralBlocks.encode row).first _) = _
    rw [short_adjacent,longRow,h]

private theorem adjacent_of_display (pre post : List (Symbol A ar)) (u v : Var ar)
    (last : Option (Var ar)) :
    (u,v) ∈ adjacent last (pre ++ [.inr u,.inr v] ++ post) := by
  induction pre generalizing last with
  | nil =>
    simp [adjacent]
  | cons z pre ih =>
    cases z with
    | inl a => exact ih none
    | inr b => exact List.mem_append_right _ (ih (some b))

private theorem adjacent_display (row : List (Symbol A ar)) (u v : Var ar)
    (h : (u,v) ∈ adjacent none row) :
    ∃ pre post, row = pre ++ [.inr u,.inr v] ++ post := by
  induction row with
  | nil => simp [adjacent] at h
  | cons z row ih =>
    cases z with
    | inl a =>
      obtain ⟨p,q,he⟩ := ih h
      exact ⟨.inl a :: p,q,congrArg (.inl a :: ·) he⟩
    | inr a =>
      cases row with
      | nil => simp [adjacent] at h
      | cons b row =>
        cases b with
        | inl b =>
          have h' : (u,v) ∈ adjacent none (.inl b :: row) := h
          obtain ⟨p,q,he⟩ := ih h'
          exact ⟨.inr a :: p,q,congrArg (.inr a :: ·) he⟩
        | inr b =>
          change (u,v) ∈ (a,b) :: adjacent (some b) row at h
          rcases List.mem_cons.mp h with e | ht
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
            exact ⟨[],row,rfl⟩
          · have h' : (u,v) ∈ adjacent none (.inr b :: row) := ht
            obtain ⟨p,q,he⟩ := ih h'
            exact ⟨.inr a :: p,q,congrArg (.inr a :: ·) he⟩

theorem core_nonAdjacent {d : ℕ} (q : Rule A d ar) (hq : q.NonAdjacent) :
    (coreTemplate q).NonAdjacent := by
  intro j p t u v he
  change core (q.body j) = _ at he
  have hn := adjacent_of_display p t u v none
  rw [←he,core_adjacent] at hn
  obtain ⟨p',t',he'⟩ := adjacent_display (q.body j) u v hn
  exact hq j p' t' u v he'

end P13.MCFG.CappedRowAlignment
