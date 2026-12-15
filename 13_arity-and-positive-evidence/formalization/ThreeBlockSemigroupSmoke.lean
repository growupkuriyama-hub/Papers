import P13.ThreeBlockSemigroup

open P13.ThreeBlockDFA

private def step (q : Bool) (a : Fin 3) : Bool :=
  if a = 2 then false else q

example : ∃ (p q : Bool), (∃ pad, run step true pad = p) ∧
    (∃ suffix, run step p suffix = true ∧ run step q suffix = false) ∧
    (∃ reset, reset ≠ [] ∧ run step p reset = q ∧ run step q reset = q) ∧
    ∃ X Y : List (Fin 3), X ≠ [] ∧ Y ≠ [] ∧ X.length = Y.length ∧ X ≠ Y ∧
      run step p X = p ∧ run step q X = q ∧ run step p Y = p ∧ run step q Y = q := by
  obtain ⟨U,V,Z,_,_,_,hp,hv,hz,uv,uz,vz,hs⟩ :=
    dfa_to_three_blocks step id true true false [] [] [0] [1] [2]
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact three_blocks_to_dfa step id true [] [] U V Z hp hv hz uv uz vz hs

#print axioms P13.ThreeBlockDFA.encode_injective
#print axioms P13.ThreeBlockDFA.three_blocks_to_exposed
#print axioms P13.ThreeBlockDFA.three_blocks_to_dfa
