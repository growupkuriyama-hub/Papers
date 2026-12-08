import P10.FlatTrieSemanticBoundary

namespace P10.Reconstruction

theorem runInternPass_readsPreserved {S I V : Type}
    (w : Nat) (key : S → I → List Nat) (update : S → I → Nat → S)
    (read : S → I → V) (frame : ∀ s i j v, j ≠ i → read (update s i v) j = read s j)
    (s : PassResult S) (xs : List I) (j : I) (hj : j ∉ xs) :
    read (runInternPass w key update s xs).tables j = read s.tables j := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hn : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
    have ht : j ∉ is := fun h => hj (List.mem_cons_of_mem _ h)
    rw [runInternPass,ih _ ht,frame]
    exact hn

/-- When the schedule processes dependencies first, every key written
by the executable pass agrees with the key reconstructed from the final
register tables. No earlier snapshot reads a later-overwritten dependency. -/
theorem replayInternPass_key_final {S I V : Type}
    (w : Nat) (key : S → I → List Nat) (update : S → I → Nat → S) (read : S → I → V)
    (needs : I → I → Prop) (noSelf : ∀ i, ¬needs i i)
    (localKey : ∀ s t i, (∀ j, needs i j → read s j = read t j) → key s i = key t i)
    (frame : ∀ s i j v, j ≠ i → read (update s i v) j = read s j)
    (s : PassResult S) (xs : List I) (ordered : xs.Pairwise (fun i j => ¬ needs i j))
    (row : I × List Nat × Nat) (hrow : row ∈ (replayInternPass w key update s xs).2) :
    row.2.1 = key (runInternPass w key update s xs).tables row.1 := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hrow)
  | cons i is ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hrow with he | ht
    · subst row
      apply localKey
      intro j hj
      have hn : j ∉ i::is := by
        intro h
        rcases List.mem_cons.mp h with heq | hi
        · exact noSelf i (heq ▸ hj)
        · exact hHead _ hi hj
      exact (runInternPass_readsPreserved w key update read frame s (i::is) j hn).symm
    · exact ih _ hTail ht

theorem replayInternPass_id_final {S I : Type}
    (w : Nat) (key : S → I → List Nat) (update : S → I → Nat → S) (read : S → I → Nat)
    (atIndex : ∀ s i v, read (update s i v) i = v)
    (frame : ∀ s i j v, j ≠ i → read (update s i v) j = read s j)
    (s : PassResult S) (xs : List I) (unique : xs.Nodup)
    (row : I × List Nat × Nat) (hrow : row ∈ (replayInternPass w key update s xs).2) :
    row.2.2 = read (runInternPass w key update s xs).tables row.1 := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hrow)
  | cons i is ih =>
    obtain ⟨hHead,hTail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hrow with he | ht
    · subst row
      rw [runInternPass,runInternPass_readsPreserved w key update read frame _ _ _ hHead]
      exact (atIndex _ _ _).symm
    · exact ih _ hTail ht

theorem replayInternPass_final_lookup {S I V : Type}
    (w : Nat) (key : S → I → List Nat) (update : S → I → Nat → S)
    (read : S → I → V) (readId : S → I → Nat) (needs : I → I → Prop)
    (noSelf : ∀ i, ¬needs i i)
    (localKey : ∀ s t i, (∀ j, needs i j → read s j = read t j) → key s i = key t i)
    (frame : ∀ s i j v, j ≠ i → read (update s i v) j = read s j)
    (atIndex : ∀ s i v, readId (update s i v) i = v)
    (idFrame : ∀ s i j v, j ≠ i → readId (update s i v) j = readId s j)
    (s : PassResult S) (xs : List I) (unique : xs.Nodup) (ordered : xs.Pairwise (fun i j => ¬needs i j))
    (i : I) (hi : i ∈ xs) :
    let F := runInternPass w key update s xs
    F.registry.dictionary.find (packWords w (key F.tables i)) = some (readId F.tables i) := by
  have he := replayInternPass_rows w key update s xs
  rw [←he] at hi
  obtain ⟨⟨j,q,v⟩,hm,hj⟩ := List.mem_map.mp hi
  change j=i at hj
  subst j
  have hkey := replayInternPass_key_final w key update read needs noSelf localKey frame s xs ordered _ hm
  have hid := replayInternPass_id_final w key update readId atIndex idFrame s xs unique _ hm
  dsimp only at hkey hid ⊢
  rw [←hkey,←hid]
  exact replayInternPass_find w key update s xs _ hm

end P10.Reconstruction
