import P13.BoundedRegular

open P13 P13.Scan

private def bitPair : Word Bool := FreeMonoid.ofList [false,true]
private def sampleWord : Word Bool := FreeMonoid.ofList [false,true,false,true]

example : BoundedShape 2 1 sampleWord := by
  refine ⟨[(bitPair,2)],by decide,?_,rfl⟩
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  decide

example : ¬ BoundedShape 2 0 sampleWord := by
  rintro ⟨ps,hl,_,he⟩
  have hn : ps=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hn] at he
  have h0 := congrArg FreeMonoid.length he
  change 0=4 at h0
  omega

example : ∃ (E : RegularExpression Bool) (K : ℕ),
    sampleWord.toList ∈ E.matches' ∧
    ∀ n : ℕ, ({w : Word Bool | w.length≤n ∧ w.toList ∈ E.matches'}).ncard ≤ K*(n+1) := by
  obtain ⟨E,hE⟩ := bounded_shape_is_regular (A:=Bool) 2 1
  obtain ⟨K,hK⟩ := bounded_shape_polynomial (A:=Bool) 2 1
  refine ⟨E,K,(hE _).mpr ?_,?_⟩
  · refine ⟨[(bitPair,2)],by decide,?_,rfl⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    decide
  · intro n
    have hEq : {w : Word Bool | w.length≤n ∧ w.toList ∈ E.matches'} =
        {w : Word Bool | w.length≤n ∧ BoundedShape 2 1 w} := by
      ext w
      simp [hE]
    rw [hEq]
    simpa using hK n
