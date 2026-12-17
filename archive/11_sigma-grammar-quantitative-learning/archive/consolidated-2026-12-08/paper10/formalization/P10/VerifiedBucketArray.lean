import P10.LearnerTrieTrace

namespace P10.Reconstruction

abbrev RepresentativeTable (n : Nat) := Vector (Option (Fin n)) n

def representativeStep (table : RepresentativeTable n) (row : Fin n × Fin n) :
    RepresentativeTable n :=
  if table[row.1.val].isNone then table.set row.1 (some row.2) else table

def representativeFill (table : RepresentativeTable n) (rows : List (Fin n × Fin n)) :
    RepresentativeTable n := rows.foldl representativeStep table

theorem representativeStep_preserves (table : RepresentativeTable n) (row : Fin n × Fin n)
    (b x : Fin n) (h : table[b.val] = some x) :
    (representativeStep table row)[b.val] = some x := by
  unfold representativeStep
  split
  · rename_i hs
    have hne : b.val ≠ row.1.val := by
      intro he
      have hh : b = row.1 := Fin.ext he
      subst b
      simp [h] at hs
    simpa [Vector.getElem_set,hne,hne.symm] using h
  · exact h

theorem representativeStep_explains (table : RepresentativeTable n) (row : Fin n × Fin n)
    (b x : Fin n) (h : (representativeStep table row)[b.val] = some x) :
    table[b.val] = some x ∨ row = (b,x) := by
  unfold representativeStep at h
  split at h
  · by_cases hh : b = row.1
    · subst b
      exact Or.inr (Prod.ext rfl (by simpa [Vector.getElem_set] using h))
    · have hn : b.val ≠ row.1.val := fun e => hh (Fin.ext e)
      exact Or.inl (by simpa [Vector.getElem_set,hn,hn.symm] using h)
  · exact Or.inl h

theorem representativeStep_defined (table : RepresentativeTable n) (b x : Fin n) :
    ∃ v : Fin n, (representativeStep table (b,x))[b.val] = some v := by
  unfold representativeStep
  cases h : table[b.val] with
  | none => exact ⟨x,by simp [h]⟩
  | some v => exact ⟨v,by simp [h]⟩

theorem representativeFill_preserves (rows : List (Fin n × Fin n)) (table : RepresentativeTable n)
    (b x : Fin n) (h : table[b.val] = some x) : (representativeFill table rows)[b.val] = some x := by
  induction rows generalizing table with
  | nil => exact h
  | cons p ps ih => exact ih _ (representativeStep_preserves table p b x h)

theorem representativeFill_explains (rows : List (Fin n × Fin n)) (table : RepresentativeTable n)
    (b x : Fin n) (h : (representativeFill table rows)[b.val] = some x) :
    table[b.val] = some x ∨ (b,x) ∈ rows := by
  induction rows generalizing table with
  | nil => exact Or.inl h
  | cons p ps ih =>
    rcases ih (representativeStep table p) h with h₁ | h₂
    · rcases representativeStep_explains table p b x h₁ with h₃ | h₄
      · exact Or.inl h₃
      · exact Or.inr (List.mem_cons.mpr (Or.inl h₄.symm))
    · exact Or.inr (List.mem_cons_of_mem _ h₂)

theorem representativeFill_defined (rows : List (Fin n × Fin n)) (table : RepresentativeTable n)
    (b x : Fin n) (h : (b,x) ∈ rows) :
    ∃ v : Fin n, (representativeFill table rows)[b.val] = some v := by
  induction rows generalizing table with
  | nil => exact (List.not_mem_nil h).elim
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | hin
    · obtain ⟨v,hv⟩ := representativeStep_defined table b x
      exact ⟨v,representativeFill_preserves ps _ b v hv⟩
    · exact ih _ hin

def representativeOf (rows : List (Fin n × Fin n)) (b x : Fin n) : Fin n :=
  let table := representativeFill (Vector.replicate n none) rows
  table[b.val].getD x

def representativeEdges (rows : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  let table := representativeFill (Vector.replicate n none) rows
  rows.map (fun row => (row.2,table[row.1.val].getD row.2))

theorem representativeOf_mem (rows : List (Fin n × Fin n)) (b x : Fin n) (h : (b,x) ∈ rows) :
    (b,representativeOf rows b x) ∈ rows := by
  obtain ⟨v,hv⟩ := representativeFill_defined rows (Vector.replicate n none) b x h
  have he := representativeFill_explains rows (Vector.replicate n none) b v hv
  have hm := he.resolve_left (by simp)
  simpa [representativeOf,hv] using hm

theorem representativeOf_same (rows : List (Fin n × Fin n)) (b x y : Fin n)
    (h : (b,x) ∈ rows) : representativeOf rows b x = representativeOf rows b y := by
  obtain ⟨v,hv⟩ := representativeFill_defined rows (Vector.replicate n none) b x h
  simp [representativeOf,hv]

theorem representativeEdges_closure (rows : List (Fin n × Fin n)) (x y : Fin n) :
    Relation.EqvGen (fun u v => (u,v) ∈ representativeEdges rows) x y ↔
      Relation.EqvGen (fun u v => ∃ b, (b,u) ∈ rows ∧ (b,v) ∈ rows) x y := by
  constructor
  · intro h
    induction h with
    | rel s t h =>
      obtain ⟨⟨b,u⟩,hu,he⟩ := List.mem_map.mp h
      have hs : u=s := congrArg Prod.fst he
      have ht : representativeOf rows b u=t := congrArg Prod.snd he
      subst s t
      exact .rel _ _ ⟨b,hu,representativeOf_mem rows b u hu⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel u v h =>
      obtain ⟨b,hu,hv⟩ := h
      have he := representativeOf_same rows b u v hu
      have hm₁ : (u,representativeOf rows b u) ∈ representativeEdges rows :=
        List.mem_map.mpr ⟨(b,u),hu,rfl⟩
      have hm₂ : (v,representativeOf rows b u) ∈ representativeEdges rows := by
        rw [he]
        exact List.mem_map.mpr ⟨(b,v),hv,rfl⟩
      exact .trans _ _ _ (.rel _ _ hm₁) (.symm _ _ (.rel _ _ hm₂))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end P10.Reconstruction
