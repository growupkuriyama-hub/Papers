import P13.IntervalMergeNumbering

/-! Executable run numbering is semantically transparent. The child
environment has at index j the product of the corresponding block
of the original child tuple. The proof treats row boundaries exactly. -/
namespace P13.IntervalMerge

variable {A J X M : Type*} [DecidableEq J] [Monoid M]

def rawValue (lit : A→M) (arg : J→X→M) : Atom A J X→M
  | .inl a => lit a
  | .inr (j,x) => arg j x

def rawSpell (lit : A→M) (arg : J→X→M) (xs : List (Atom A J X)) : M :=
  (xs.map (rawValue lit arg)).prod

def runValue (lit : A→M) (arg : J→X→M) : Run A J X→M
  | .inl a => lit a
  | .inr (j,xs) => (xs.map (arg j)).prod

def runSpell (lit : A→M) (arg : J→X→M) (rs : List (Run A J X)) : M :=
  (rs.map (runValue lit arg)).prod

omit [DecidableEq J] in
theorem rawSpell_append (lit : A→M) (arg : J→X→M) (a b : List (Atom A J X)) :
    rawSpell lit arg (a++b)=rawSpell lit arg a*rawSpell lit arg b := by
  simp only [rawSpell,List.map_append,List.prod_append]

omit [DecidableEq J] in
theorem eval_expandRun (lit : A→M) (arg : J→X→M) (x : Run A J X) :
    rawSpell lit arg (expandRun x)=runValue lit arg x := by
  rcases x with a|⟨j,xs⟩
  · simp [expandRun,rawSpell,rawValue,runValue]
  · simp [expandRun,rawSpell,rawValue,runValue,List.map_map,Function.comp_def]

omit [DecidableEq J] in
theorem expand_evaluates (lit : A→M) (arg : J→X→M) (rs : List (Run A J X)) :
    rawSpell lit arg (expand rs)=runSpell lit arg rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [expand_cons,rawSpell_append,eval_expandRun,ih]
    rfl

theorem pack_evaluates (lit : A→M) (arg : J→X→M) (xs : List (Atom A J X)) :
    runSpell lit arg (pack xs)=rawSpell lit arg xs := by
  rw [← expand_evaluates,expand_pack]

theorem groups_append (j : J) (xs ys : List (Run A J X)) :
    runGroups j (xs++ys)=runGroups j xs++runGroups j ys :=
  List.filterMap_append ..

def Agreement (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M) (rs : List (Run A J X)) : Prop :=
  ∀ (j : J) (n : ℕ) (h : n<(runGroups j rs).length),
    next j (c j+n)=(((runGroups j rs)[n]'h).map (old j)).prod

theorem agreement_literal (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M) (a : A)
    (rs : List (Run A J X)) (h : Agreement c old next (.inl a::rs)) : Agreement c old next rs := h

theorem agreement_head (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M) (j : J) (xs : List X)
    (rs : List (Run A J X)) (h : Agreement c old next (.inr (j,xs)::rs)) :
    next j (c j) = (xs.map (old j)).prod := by
  have hn : 0<(runGroups j (.inr (j,xs)::rs)).length := by simp [runGroups,selectGroup]
  have hh := h j 0 hn
  simpa only [runGroups,List.filterMap_cons,selectGroup,if_true,List.getElem_cons_zero,Nat.add_zero] using hh

theorem agreement_tail (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M) (j : J) (xs : List X)
    (rs : List (Run A J X)) (h : Agreement c old next (.inr (j,xs)::rs)) :
    Agreement (bump c j) old next rs := by
  intro k n hn
  by_cases hK : k=j
  · subst k
    have hN : n+1<(runGroups j (.inr (j,xs)::rs)).length := by
      simpa [runGroups,selectGroup] using hn
    have hh := h j (n+1) hN
    simpa [bump,runGroups,selectGroup,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using hh
  · have hN : n<(runGroups k (.inr (j,xs)::rs)).length := by
      simpa [runGroups,selectGroup,hK] using hn
    have hh := h k n hN
    simpa [bump,runGroups,selectGroup,hK] using hh

theorem number_evaluates (lit : A→M) (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M)
    (rs : List (Run A J X)) (h : Agreement c old next rs) :
    rawSpell lit next (number c rs)=runSpell lit old rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rcases r with a|⟨j,xs⟩
    · change lit a*rawSpell lit next (number c rs)=lit a*runSpell lit old rs
      rw [ih c (agreement_literal c old next a rs h)]
    · change next j (c j)*rawSpell lit next (number (bump c j) rs)=
        (xs.map (old j)).prod*runSpell lit old rs
      rw [agreement_head c old next j xs rs h,ih _ (agreement_tail c old next j xs rs h)]

theorem agreement_append_left (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M)
    (rs ts : List (Run A J X)) (h : Agreement c old next (rs++ts)) : Agreement c old next rs := by
  intro j n hn
  have hh : n<(runGroups j (rs++ts)).length := by
    rw [groups_append,List.length_append]; omega
  have hc := h j n hh
  simpa only [groups_append,List.getElem_append_left hn] using hc

theorem agreement_append_right (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M)
    (rs ts : List (Run A J X)) (h : Agreement c old next (rs++ts)) :
    Agreement (advance c rs) old next ts := by
  intro j n hn
  have hh : (runGroups j rs).length+n<(runGroups j (rs++ts)).length := by
    rw [groups_append,List.length_append]; omega
  have hc := h j ((runGroups j rs).length+n) hh
  have hB : (runGroups j rs).length ≤ (runGroups j rs).length+n := Nat.le_add_right _ _
  simpa only [advance,Nat.add_assoc,groups_append,List.getElem_append_right hB,
    Nat.add_sub_cancel_left] using hc

theorem numberRows_evaluate (lit : A→M) (c : J→ℕ) (old : J→X→M) (next : J→ℕ→M)
    (rows : List (List (Run A J X))) (h : Agreement c old next rows.flatten) :
    (numberRows c rows).map (rawSpell lit next)=rows.map (runSpell lit old) := by
  induction rows generalizing c with
  | nil => rfl
  | cons row rows ih =>
    refine List.cons.injEq _ _ _ _ |>.mpr ⟨?_,?_⟩
    · exact number_evaluates lit c old next row (agreement_append_left c old next row rows.flatten h)
    · exact ih _ (agreement_append_right c old next row rows.flatten h)

end P13.IntervalMerge
