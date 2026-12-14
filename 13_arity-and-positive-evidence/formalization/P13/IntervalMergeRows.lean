import P13.IntervalMergeRuns

/-! Parent coarsening followed by one physical pass over each output
row. The resulting maximal groups of each child are a genuine
interval partition of its original component sequence. -/
namespace P13.IntervalMerge
variable {A J X : Type*}

theorem project_length (ns : List ℕ) (xs : List X) : (project ns xs).length=ns.length := by
  induction ns generalizing xs with
  | nil => rfl
  | cons n ns ih => simp [project,ih]

theorem project_nonempty_blocks (ns : List ℕ) (xs : List X)
    (h : ns.sum=xs.length) (hp : ∀ n∈ns,0<n) :
    ∀ b∈project ns xs,b≠[] := by
  induction ns generalizing xs with
  | nil => simp [project]
  | cons n ns ih =>
    intro b hb
    rw [project] at hb
    have hl : n≤xs.length := by simp only [List.sum_cons] at h; omega
    rcases List.mem_cons.mp hb with rfl|hs
    · apply List.length_pos_iff.mp
      rw [List.length_take_of_le hl]
      exact hp n List.mem_cons_self
    · apply ih (xs.drop n) _ _ b hs
      · rw [List.length_drop]
        simp only [List.sum_cons] at h
        omega
      · exact fun m hm => hp m (List.mem_cons_of_mem _ hm)

theorem project_mem_source (ns : List ℕ) (xs : List X) (h : ns.sum=xs.length)
    {b : List X} (hb : b∈project ns xs) {x : X} (hx : x∈b) : x∈xs := by
  have he := project_flatten ns xs h
  exact he ▸ (List.mem_flatten.mpr ⟨b,hb,hx⟩)

theorem concat_project (ns : List ℕ) (xs : List (List X)) (h : ns.sum=xs.length) :
    ((project ns xs).map List.flatten).flatten=xs.flatten := by
  have hh (as : List (List (List X))) : (as.map List.flatten).flatten=as.flatten.flatten := by
    induction as with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,ih]
  rw [hh,project_flatten ns xs h]

variable [DecidableEq J]

def mergeRows (ns : List ℕ) (rows : List (List (Atom A J X))) : List (List (Run A J X)) :=
  (project ns rows).map (fun part => pack part.flatten)

theorem mergeRows_length (ns : List ℕ) (rows : List (List (Atom A J X))) :
    (mergeRows ns rows).length=ns.length := by
  simp [mergeRows,project_length]

theorem mergeRows_expand (ns : List ℕ) (rows : List (List (Atom A J X)))
    (hn : ns.sum=rows.length) :
    expand (mergeRows ns rows).flatten=rows.flatten := by
  have he (ps : List (List (List (Atom A J X)))) :
      expand (ps.map (fun part => pack part.flatten)).flatten=(ps.map List.flatten).flatten := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.flatten_cons,expand_append,expand_pack,ih]
  rw [mergeRows,he,concat_project ns rows hn]

theorem mergeRows_separated (ns : List ℕ) (rows : List (List (Atom A J X))) :
    ∀ r∈mergeRows ns rows,separated r := by
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  exact separated_pack x.flatten

theorem mergeRows_positive (ns : List ℕ) (rows : List (List (Atom A J X))) :
    ∀ x∈(mergeRows ns rows).flatten,runPositive x := by
  intro x hx
  obtain ⟨r,hr,hX⟩ := List.mem_flatten.mp hx
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hr
  exact positive_pack l.flatten x hX

theorem mergeRows_output_nonempty (ns : List ℕ) (rows : List (List (Atom A J X)))
    (hn : ns.sum=rows.length) (hn' : ∀ n∈ns,0<n) (hp : ∀ r∈rows,r≠[]) :
    ∀ r∈mergeRows ns rows,r≠[] := by
  intro r hr
  obtain ⟨l,hL,rfl⟩ := List.mem_map.mp hr
  have hNE := project_nonempty_blocks ns rows hn hn' l hL
  cases l with
  | nil => exact (hNE rfl).elim
  | cons r rs =>
    intro he
    have hE := expand_pack (r::rs).flatten
    rw [he] at hE
    have hR := hp r (project_mem_source ns rows hn hL List.mem_cons_self)
    exact hR (List.append_eq_nil_iff.mp hE.symm).1

theorem mergeRows_weight (ns : List ℕ) (rows : List (List (Atom A J X)))
    (hn : ns.sum=rows.length) :
    (mergeRows ns rows).flatten.length≤rows.flatten.length := by
  have h (ps : List (List (List (Atom A J X)))) :
      (ps.map (fun part => pack part.flatten)).flatten.length≤(ps.map List.flatten).flatten.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append]
      exact Nat.add_le_add (length_pack p.flatten) ih
  rw [mergeRows,← concat_project ns rows hn]
  exact h _

theorem child_partition (ns : List ℕ) (rows : List (List (Atom A J X)))
    (hn : ns.sum=rows.length) (j : J) (d : ℕ) (hd : 0<d) (hLen : (atomIndices j rows.flatten).length=d) :
    ∃ b : Cuts d,project (widths (List.ofFn b)) (atomIndices j rows.flatten)=
      runGroups j (mergeRows ns rows).flatten := by
  let gs := runGroups j (mergeRows ns rows).flatten
  have he : gs.flatten=atomIndices j rows.flatten := by
    rw [←atomIndices_expand,mergeRows_expand ns rows hn]
  have hP : ∀ g∈gs,g≠[] := child_groups_positive _ _ (mergeRows_positive ns rows)
  have hNE : gs≠[] := by
    intro he'
    rw [he'] at he
    have h0 := congrArg List.length he
    rw [hLen] at h0
    exact Nat.ne_of_gt hd h0.symm
  obtain ⟨b,hB⟩ := interval_cover d gs hNE hP ((congrArg List.length he).trans hLen)
  exact ⟨b,he ▸ hB⟩

end P13.IntervalMerge
