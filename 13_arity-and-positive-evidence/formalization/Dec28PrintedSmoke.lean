import P13.GeneralEdition

/-! The main statements of the edition of 28 December 2026 for arbitrary trim MCFGs. -/
open P13 P13.General P11.FixedTyping P13.MainEvidence P13.TupleContext P13.Observation

#check @evidence_upper
#check @evidence_lower
#check @completion_upper
#check @short_representatives
#check @fixed_rank_upper
#check @reduced_samples
#check @word_samples
#check @conservative_learner

-- The definition of a presentation is satisfiable with empty components:
-- the single rule S → λ presents the language of the empty word.
def emptyGrammar : Grammar Bool Unit where
  fan := fun _ => 1
  fan_pos := fun _ => Nat.one_pos
  start := ()
  start_fan := rfl
  rules := {((), ⟨0, fun _ => (), [[]]⟩)}
  rows := by rintro X r h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
  bound := by rintro X r h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [vars]
  ordered := by
    rintro X r h i hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact absurd hi (Nat.not_lt_zero i)

theorem empty_der : Der emptyGrammar () [[]] :=
  Der.node (G := emptyGrammar) (r := ⟨0, fun _ => (), [[]]⟩) rfl (fun _ => [])
    fun i hi => absurd hi (Nat.not_lt_zero i)

theorem empty_lang : words (lang emptyGrammar) = {1} := by
  ext w
  constructor
  · intro hw
    have hw : Der emptyGrammar () [w.toList] := hw
    generalize hy : [w.toList] = y at hw
    cases hw with
    | node h ys _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      have : w.toList = [] := by simpa [Rule.eval, spell] using hy
      exact FreeMonoid.toList.injective this
  · rintro rfl
    exact empty_der

example {S : Type} [Semigroup S] (s : PosWord Bool →ₙ* S) (f h : ℕ) (hf : 0 < f) :
    IsTarget s f h {1} := by
  refine ⟨Unit, inferInstance, emptyGrammar, {((), ⟨0, fun _ => (), [[]]⟩)}, 1,
    ⟨⟨fun _ => ⟨_, .root⟩, fun _ => ⟨_, empty_der⟩⟩, fun x => ?_, fun _ => hf, ⟨le_rfl, ?_⟩, ?_⟩,
    empty_lang⟩
  · simp [emptyGrammar]
  · rintro X r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨_, fun _ => [], .root, fun i hi => absurd hi (Nat.not_lt_zero i),
      by simp [Rule.eval, General.spell, General.fill]⟩
  · rw [empty_lang]; exact EditionDec28.one_promised s h

#print axioms evidence_upper
#print axioms evidence_lower
#print axioms completion_upper
#print axioms short_representatives
#print axioms fixed_rank_upper
#print axioms reduced_samples
#print axioms word_samples
#print axioms conservative_learner
