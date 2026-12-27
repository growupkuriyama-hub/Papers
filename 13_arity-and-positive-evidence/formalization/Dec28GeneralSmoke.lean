import P13.GeneralSurround
import P13.GeneralThickness

/-! Arbitrary MCFGs with possibly empty components. -/
open P13.General

-- The earlier Lemma 2.4(c): the gap of every node that was nonempty stays nonempty.
example {A N : Type} [Fintype N] (G : Grammar A N) (hG : Trim G) (f T : ℕ)
    (hf : ∀ X, G.fan X ≤ f) (hT : ThickLE G T) (X : N) (vs : Tup A) (hv : Ctx G X vs) :
    ∃ us, Ctx G X us ∧ us.length = vs.length ∧ (∀ y, Der G X y → fill us y ∈ lang G) ∧
      (∀ j, comp vs j ≠ [] → comp us j ≠ []) ∧
      total us ≤ Fintype.card N * 2^(f+1) * (T + (f+1) * (Fintype.card N * 2^(f+1)) * T) :=
  short_surrounding hG hf hT hv

-- A grammar with an empty component: A → (a, λ), S → x₁ x₂.
example : ∃ G : Grammar Unit Bool, G.fan true = 2 ∧ lang G = {[()]} := by
  let rS : Rule Unit Bool := ⟨1, fun _ => true, [[Sum.inr (0,0), Sum.inr (0,1)]]⟩
  let rA : Rule Unit Bool := ⟨0, fun _ => true, [[Sum.inl ()], []]⟩
  let G : Grammar Unit Bool :=
    { fan := fun b => if b then 2 else 1
      fan_pos := by decide
      start := false
      start_fan := rfl
      rules := {(false, rS), (true, rA)}
      rows := by
        rintro X r (h | h) <;> cases h <;> rfl
      bound := by
        rintro X r (h | h) <;> cases h <;> simp [rS, rA, vars]
      ordered := by
        rintro X r (h | h) <;> cases h
        · intro i hi
          have : i = 0 := Nat.lt_one_iff.mp hi
          subst this
          rfl
        · intro i hi
          exact absurd hi (Nat.not_lt_zero i) }
  have hA : ∀ y, Der G true y → y = [[()], []] := by
    intro y hy
    generalize hX : true = X at hy
    cases hy with
    | node h ys kids =>
      subst hX
      rcases h with h | h
      · cases h
      · cases h; rfl
  refine ⟨G, rfl, Set.ext fun w => ⟨fun hw => ?_, ?_⟩⟩
  · have hw : Der G false [w] := hw
    generalize hX : false = X at hw
    generalize hY : [w] = y at hw
    cases hw with
    | node h ys kids =>
      subst hX
      rcases h with h | h
      · cases h
        have := hA _ (kids 0 Nat.one_pos)
        simp [Rule.eval, rS, spell, comp, this] at hY
        simpa using hY
      · cases h
  · rintro rfl
    have h1 : Der G true [[()], []] :=
      Der.node (G := G) (r := rA) (Or.inr rfl) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    exact Der.node (G := G) (r := rS) (Or.inl rfl) (fun _ => [[()], []]) fun i _ => h1

#check @short_around
#print axioms short_around
#print axioms short_surrounding
#print axioms Ctx.accepts
#print axioms mu_le_ruleMu
#print axioms ruleMu_le
#print axioms mu_le_thick
#print axioms empty_word_measures
#print axioms thick_le_size
