import P13.OperatorTexts

namespace P13.OperatorTexts

open P11

variable {W H : Type*} [DecidableEq W]
variable {op : Finset W → H} {lang : H → Set W}
variable {accept : Finset W → W → Bool}
variable {correct : ∀ K w, accept K w = true ↔ w ∈ lang (op K)}

/-- The learner built from a valid operator has a length-zero lock at
the empty language. The absence of texts is not used to assume a
semantic locking sequence. -/
theorem dec19_empty_initial_lock {family : Set (Set W)}
    (hV : Valid op lang family) (hEmpty : (∅ : Set W) ∈ family) :
    SemanticLock (hypothesis op lang accept correct) lang ∅ [] := by
  have h := empty_target_initial_exact op lang accept correct hV hEmpty
  refine ⟨by simp, h, ?_⟩
  intro e he
  cases e with
  | nil => exact h
  | cons w ws => exact (he w List.mem_cons_self).elim

#print axioms dec19_empty_initial_lock
#print axioms empty_target_has_no_text

end P13.OperatorTexts
