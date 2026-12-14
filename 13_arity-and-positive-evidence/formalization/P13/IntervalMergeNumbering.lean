import P13.IntervalMergeRows

/-! Number compressed runs independently within each child.
The running offsets persist across output rows, without merging a
run across an output boundary. -/
namespace P13.IntervalMerge

variable {A J X : Type*} [DecidableEq J]

def bump (c : J→ℕ) (j : J) : J→ℕ := fun k => if k=j then c k+1 else c k

def number (c : J→ℕ) : List (Run A J X) → List (Atom A J ℕ)
  | [] => []
  | .inl a::xs => .inl a::number c xs
  | .inr (j,_)::xs => .inr (j,c j)::number (bump c j) xs

def advance (c : J→ℕ) (rs : List (Run A J X)) : J→ℕ :=
  fun j => c j+(runGroups j rs).length

def numberRows (c : J→ℕ) : List (List (Run A J X)) → List (List (Atom A J ℕ))
  | [] => []
  | row::rs => number c row :: numberRows (advance c row) rs

theorem advance_literal (c : J→ℕ) (a : A) (rs : List (Run A J X)) :
    advance c (.inl a::rs)=advance c rs := rfl

theorem advance_run (c : J→ℕ) (j : J) (xs : List X) (rs : List (Run A J X)) :
    advance c (.inr (j,xs)::rs)=advance (bump c j) rs := by
  funext k
  by_cases h : k=j <;> simp [advance,bump,runGroups,selectGroup,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem number_append (c : J→ℕ) (rs ts : List (Run A J X)) :
    number c (rs++ts)=number c rs++number (advance c rs) ts := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rcases r with a|⟨j,xs⟩
    · simp only [List.cons_append,number,advance_literal,ih]
    · simp only [List.cons_append,number,advance_run,ih]

theorem numberRows_flatten (c : J→ℕ) (rs : List (List (Run A J X))) :
    (numberRows c rs).flatten=number c rs.flatten := by
  induction rs generalizing c with
  | nil => rfl
  | cons p ps ih => simp only [numberRows,List.flatten_cons,ih,number_append]

theorem number_ordered (c : J→ℕ) (j : J) (rs : List (Run A J X)) :
    atomIndices j (number c rs)=List.range' (c j) (runGroups j rs).length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rcases r with a|⟨i,xs⟩
    · exact ih c
    · by_cases he : j=i
      · subst i
        have h := ih (bump c j)
        change atomIndices j (.inr (j,c j)::number (bump c j) rs)=
          List.range' (c j) (runGroups j (.inr (j,xs)::rs)).length
        simp only [atomIndices,runGroups,List.filterMap_cons,selectAtom,selectGroup,if_pos rfl,
          List.length_cons,List.range'_succ] at h ⊢
        rw [h]
        simp [bump,List.range'_succ]
      · have h := ih (bump c i)
        change atomIndices j (.inr (i,c i)::number (bump c i) rs)=
          List.range' (c j) (runGroups j (.inr (i,xs)::rs)).length
        simp only [atomIndices,runGroups,List.filterMap_cons,selectAtom,selectGroup,if_neg he,bump] at h ⊢
        simpa only [if_neg he] using h

theorem numberRows_ordered (j : J) (rs : List (List (Run A J X))) :
    atomIndices j (numberRows (fun _ => 0) rs).flatten=
      List.range (runGroups j rs.flatten).length := by
  rw [numberRows_flatten,number_ordered,List.range_eq_range']

theorem number_len (c : J→ℕ) (rs : List (Run A J X)) : (number c rs).length=rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => cases r with
    | inl a => simp [number,ih]
    | inr r => rcases r with ⟨j,xs⟩; simp [number,ih]

def tags : List (Run A J X) → List (Option J) :=
  List.map (fun x => x.elim (fun _ => none) (fun r => some r.1))

def numberTags : List (Atom A J ℕ) → List (Option J) :=
  List.map (fun x => x.elim (fun _ => none) (fun r => some r.1))

def apart : List (Option J) → Prop
  | [] | [_] => True
  | x::y::t => (∀ j,x=some j → y≠some j) ∧ apart (y::t)

omit [DecidableEq J] in
theorem apart_of_separated (rs : List (Run A J X)) (h : separated rs) : apart (tags rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    cases rs with
    | nil => trivial
    | cons t ts =>
      change separates r t ∧ separated (t::ts) at h
      refine ⟨?_,ih h.2⟩
      rcases r with a|⟨k,xs⟩
      · intro j hj; cases hj
      · rcases t with b|⟨l,ys⟩
        · intro j _ hj; cases hj
        · intro j hj hl
          exact h.1 (Option.some.inj hj |>.trans (Option.some.inj hl).symm)

theorem numberTags_same (c : J→ℕ) (rs : List (Run A J X)) :
    numberTags (number c rs)=tags rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rcases r with a|⟨j,xs⟩
    · exact congrArg (none::·) (ih c)
    · exact congrArg (some j::·) (ih (bump c j))

theorem numbered_separated (c : J→ℕ) (rs : List (Run A J X)) (h : separated rs) :
    apart (numberTags (number c rs)) := by
  rw [numberTags_same]
  exact apart_of_separated rs h

end P13.IntervalMerge
