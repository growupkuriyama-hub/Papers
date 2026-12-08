import P10.FlatTrieLearner

namespace P10.Reconstruction

/-- Ghost replay of an executable visit stream. The extra words are for
proofs and do not need to be retained by the finite-register implementation. -/
def replayInternPass {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) :
    PassResult S → List I → PassResult S × List (I × List Nat × Nat)
  | state, [] => (state,[])
  | state, i::rest =>
    let words := key state.tables i
    let bits := packWords w words
    let ins := state.registry.intern bits
    let tail := replayInternPass w key record
      ⟨record state.tables i ins.2,ins.1,state.steps+1,
        state.work + 1 + bits.length + state.registry.internCost bits⟩ rest
    (tail.1,(i,words,ins.2)::tail.2)

theorem replayInternPass_result {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I) :
    (replayInternPass w key record state xs).1 = runInternPass w key record state xs := by
  induction xs generalizing state with
  | nil => rfl
  | cons i rest ih => simp [replayInternPass,runInternPass,ih]

theorem replayInternPass_rows {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I) :
    (replayInternPass w key record state xs).2.map Prod.fst = xs := by
  induction xs generalizing state with
  | nil => rfl
  | cons i rest ih => simp [replayInternPass,ih]

theorem runInternPass_preserves {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I)
    (k : List Bool) (j : Nat) (h : state.registry.dictionary.find k = some j) :
    (runInternPass w key record state xs).registry.dictionary.find k = some j := by
  induction xs generalizing state with
  | nil => exact h
  | cons i rest ih =>
    exact ih _ (state.registry.intern_preserves (packWords w (key state.tables i)) k j h)

theorem runInternPass_valid {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I) (h : state.registry.Valid) :
    (runInternPass w key record state xs).registry.Valid := by
  induction xs generalizing state with
  | nil => exact h
  | cons i rest ih =>
    exact ih _ (state.registry.intern_valid (packWords w (key state.tables i)) h)

theorem replayInternPass_find {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I)
    (t : I × List Nat × Nat) (h : t ∈ (replayInternPass w key record state xs).2) :
    (runInternPass w key record state xs).registry.dictionary.find (packWords w t.2.1) = some t.2.2 := by
  induction xs generalizing state with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons i rest ih =>
    rcases List.mem_cons.mp h with h | ht
    · subst t
      rw [runInternPass]
      exact runInternPass_preserves _ _ _ _ _ _ _
        (state.registry.intern_find (packWords w (key state.tables i)))
    · exact ih _ ht

theorem replayInternPass_ids {S I : Type} (w : Nat) (key : S → I → List Nat)
    (record : S → I → Nat → S) (state : PassResult S) (xs : List I)
    (valid : state.registry.Valid) (hw : 0<w)
    (u v : I × List Nat × Nat)
    (hu : u ∈ (replayInternPass w key record state xs).2)
    (hv : v ∈ (replayInternPass w key record state xs).2)
    (hf : ∀ x ∈ u.2.1, x < 2^w) (hg : ∀ x ∈ v.2.1, x < 2^w) :
    u.2.2 = v.2.2 ↔ u.2.1 = v.2.1 := by
  have hvalid := runInternPass_valid w key record state xs valid
  have hu := replayInternPass_find w key record state xs u hu
  have hv := replayInternPass_find w key record state xs v hv
  constructor
  · intro h
    rw [h] at hu
    exact packWords_inj hw hf hg (hvalid.2 _ _ _ hu hv)
  · intro h
    rw [h] at hu
    exact Option.some.inj (hu.symm.trans hv)

end P10.Reconstruction
