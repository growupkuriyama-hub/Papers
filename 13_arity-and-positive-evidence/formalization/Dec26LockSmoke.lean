import P13.TextObstruction

open P11

-- Definition 2.5 allows arbitrary hypotheses, language maps and finite extensions.
example {T H : Type} [Encodable T] (L : Set T) (hL : L.Nonempty)
    (f : List T → H) (lang : H → Set T) (h : TxtExOn f lang L) :
    ∃ u : List T, (∀ x ∈ u, x ∈ L) ∧
      ∀ v : List T, (∀ x ∈ v, x ∈ L) → lang (f (u ++ v)) = L := by
  obtain ⟨u,hu⟩ := P13.semantic_lock_exists hL h
  exact ⟨u,hu.1,hu.2.2⟩

#print axioms P13.semantic_lock_exists
#print axioms P13.Examples.ThreeBlocks.finite_obstruction
