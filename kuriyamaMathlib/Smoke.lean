import KuriyamaMathlib

open KuriyamaMathlib.Foundation KuriyamaMathlib.TypedWords

-- Check representative public declarations through the single public import.
#check Grammar.refine_lang
#check distribution_congruence
#check semantic_lock_exclusion
#check FixedTyping.wordSubst_extendTyping
#check subTwo_refine
#check Observation.safe_maximal
#check Observation.all_tests_iff_paper11

#print axioms Grammar.refine_lang
#print axioms distribution_congruence
#print axioms semantic_lock_exclusion
#print axioms FixedTyping.wordSubst_extendTyping
#print axioms subTwo_refine
#print axioms Observation.safe_maximal
#print axioms Observation.all_tests_iff_paper11

#check KuriyamaMathlib.cut_append_middle
#check KuriyamaMathlib.typed_polar_galois
#check KuriyamaMathlib.one_word_deletion_capture
#check KuriyamaMathlib.wordDist_iff_singleton_frames
#print axioms KuriyamaMathlib.cut_append_middle
#print axioms KuriyamaMathlib.typed_polar_galois
#print axioms KuriyamaMathlib.one_word_deletion_capture
#print axioms KuriyamaMathlib.wordDist_iff_singleton_frames

#print axioms KuriyamaMathlib.singleton_typedClosure_eq_iff
#print axioms KuriyamaMathlib.wordSubst_iff_singletonClosureSubst
#print axioms KuriyamaMathlib.listExtendedTyping_pos_ne_nil
#print axioms KuriyamaMathlib.positiveWordSubst_iff_singletonClosureSubst

section
open KuriyamaMathlib

private def negativeLanguage : Set (List Bool) :=
  {w | w = [true] ∨ w = [false] ∨ w = [true, true]}

/-- Same type and a common empty frame do not imply substitutability:
the frame ([true], []) distinguishes the singleton kernels. -/
example : ¬ SingletonClosureSubst negativeLanguage (fun _ => ()) := by
  intro h
  have he := h (x := [true]) (y := [false]) rfl (by
    refine ⟨([], []), ?_⟩
    simp [frames, negativeLanguage])
  have hf := (singleton_typedClosure_eq_iff negativeLanguage
    (fun _ => ()) [true] [false] rfl).mp he
  have ht : ([true], []) ∈ frames negativeLanguage {[true]} := by
    simp [frames, negativeLanguage]
  rw [hf] at ht
  simp [frames, negativeLanguage] at ht

end

#print axioms KuriyamaMathlib.positiveListClosureSubst_of_refines
#print axioms KuriyamaMathlib.singletonClosureSubst_iff_positiveList_of_fresh

section LegacyCFG
open KuriyamaMathlib KuriyamaMathlib.LegacyCFG

#print axioms distribution_eq_frames
#print axioms shared_iff_frames_nonempty
#print axioms observationSubstitutable_iff_positiveListClosure
#print axioms observationSubstitutable_of_sameFibre

private def epsilonLanguage : Set (List Unit) := {w | w = [] ∨ w = [()]}

private theorem nonempty_factor_unique {l x r : List Unit}
    (h : l ++ x ++ r ∈ epsilonLanguage) (hx : x ≠ []) : x = [()] := by
  have hlen : (l ++ x ++ r).length ≤ 1 := by
    rcases h with h | h <;> simp [h]
  simp only [List.length_append] at hlen
  cases x with
  | nil => exact (hx rfl).elim
  | cons a tail =>
    cases a
    cases tail with
    | nil => rfl
    | cons b tail =>
      simp only [List.length_cons] at hlen
      omega

example : ObservationSubstitutable (fun _ => ()) epsilonLanguage := by
  intro x y hx hy _ hc
  obtain ⟨l, r, hxl, hyl⟩ := hc
  rw [nonempty_factor_unique hxl hx, nonempty_factor_unique hyl hy]

example : ¬ SingletonClosureSubst epsilonLanguage (fun _ => ()) := by
  intro h
  have he := h (x := []) (y := [()]) rfl (by
    refine ⟨([], []), ?_⟩
    simp [frames, epsilonLanguage])
  have hf := (singleton_typedClosure_eq_iff epsilonLanguage
    (fun _ => ()) [] [()] rfl).mp he
  have ht : ([], [()]) ∈ frames epsilonLanguage {[]} := by
    simp [frames, epsilonLanguage]
  rw [hf] at ht
  simp [frames, epsilonLanguage] at ht

end LegacyCFG

section LegacyMCFG
open KuriyamaMathlib.LegacyMCFG

#print axioms tupleObservation_refines
#print axioms namedFill_twoSided
#print axioms exists_twoSided
#print axioms namedDistribution_one_iff
#print axioms namedSharesContext_one_iff

example : tupleObservation List.length (fun i : Fin 2 =>
    if i = 0 then [true] else [true, false]) = (fun i => if i = 0 then 1 else 2) := by
  funext i
  by_cases h : i = 0 <;> simp [tupleObservation, h]

-- Named hole order [1, 0] is intentional: filling follows the names.
example : rawNamedFill (⟨[[], [], []], [1, 0]⟩ : RawNamedSentenceContext Bool 2)
    (fun i => if i = 0 then [false] else [true]) = [true, false] := by
  decide

end LegacyMCFG
