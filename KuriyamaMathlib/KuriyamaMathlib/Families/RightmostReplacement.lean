import KuriyamaMathlib.Core.WordCuts
import KuriyamaMathlib.Families.BracketedEnumeration

/-! Exact rightmost-leaf replacement for the five-letter doubling family.
The index k denotes height k+1. This avoids assuming a general node
occurrence theorem: the particular suffix required by lem:one-word
forces a rightmost binary spine ending in a unary node. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def cleanTail : Nat → Word Letter
  | 0 => cleanWord 1
  | k + 1 => cleanTail k ++ [binaryClose]

def markedTail : Nat → Word Letter
  | 0 => unaryWord 1
  | k + 1 => markedTail k ++ [binaryClose]

def rightPrefix : Nat → Word Letter
  | 0 => []
  | k + 1 => [binaryOpen] ++ cleanWord (k + 1) ++ rightPrefix k

def markedRightTree : (k : Nat) → Tree (k + 1)
  | 0 => unaryTree 1
  | k + 1 => .binary (cleanTree (k + 1)) (markedRightTree k)

theorem cleanTail_length (k : Nat) : (cleanTail k).length = k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cleanTail, List.length_append, List.length_singleton, ih]
    omega

theorem markedTail_length (k : Nat) : (markedTail k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [markedTail, List.length_append, List.length_singleton, ih]
    omega

theorem cleanWord_rightSplit (k : Nat) :
    cleanWord (k + 1) = rightPrefix k ++ cleanTail k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cleanWord_succ (k + 1)]
    simp only [rightPrefix, cleanTail, ih, List.append_assoc]

theorem markedRightTree_split (k : Nat) :
    (markedRightTree k).serialize = rightPrefix k ++ markedTail k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [binaryOpen] ++ cleanWord (k + 1) ++
      (markedRightTree k).serialize ++ [binaryClose] = _
    simp only [rightPrefix, markedTail, ih, List.append_assoc]

theorem rightPrefix_length (k : Nat) :
    (rightPrefix k).length = 3 * 2 ^ (k + 1) - (k + 1) - 5 := by
  have h := cleanWord_length_add_two (k + 1)
  rw [cleanWord_rightSplit, List.length_append, cleanTail_length] at h
  omega

/-- The special suffix replacement used in the manuscript. -/
theorem suffix_replace (k : Nat) :
    ∀ (t : Tree (k + 1)) (y : Word Letter),
      t.serialize = y ++ markedTail k →
      ∃ t' : Tree (k + 1), t'.serialize = y ++ cleanTail k := by
  induction k with
  | zero =>
    intro t y h
    cases t with
    | unary child =>
      cases child
      have h' : unaryWord 1 = y ++ unaryWord 1 := h
      have hl := congrArg List.length h'
      simp only [List.length_append] at hl
      have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
      subst y
      exact ⟨cleanTree 1, rfl⟩
    | binary l r =>
      have he : binaryClose = unaryClose :=
        last_letter_eq (p := [binaryOpen] ++ l.serialize ++ r.serialize)
          (q := y ++ [unaryOpen, Letter.leaf]) (by
            change [binaryOpen] ++ l.serialize ++ r.serialize ++ [binaryClose] =
              y ++ ([unaryOpen, Letter.leaf] ++ [unaryClose]) at h
            simpa only [List.append_assoc] using h)
      cases he
  | succ k ih =>
    intro t y h
    cases t with
    | unary child =>
      have he : unaryClose = binaryClose :=
        last_letter_eq (p := [unaryOpen] ++ child.serialize)
          (q := y ++ markedTail k) (by
            simpa only [Tree.serialize, markedTail, List.append_assoc] using h)
      cases he
    | binary l r =>
      have h' : ([binaryOpen] ++ l.serialize) ++ r.serialize = y ++ markedTail k :=
        List.append_cancel_right (by
          simpa only [Tree.serialize, markedTail, List.append_assoc] using h)
      have hle : (markedTail k).length ≤ r.serialize.length := by
        rw [markedTail_length]
        have hmin := r.length_lower
        omega
      obtain ⟨u, hu, hy⟩ := append_suffix_compare h'.symm hle
      obtain ⟨r', hr'⟩ := ih r u hu
      refine ⟨Tree.binary l r', ?_⟩
      simp only [Tree.serialize, hr', hy, cleanTail, List.append_assoc]

theorem suffix_replace_language (k : Nat) (y : Word Letter)
    (h : y ++ markedTail k ∈ fullLanguage (k + 1)) :
    y ++ cleanTail k ∈ fullLanguage (k + 1) := by
  obtain ⟨t, ht⟩ := h
  exact suffix_replace k t y ht

theorem rightmost_capture (k : Nat) :
    CaptureCondition (deletedLanguage (k + 1))
      (rightPrefix k) (markedTail k) (cleanTail k) := by
  have hw : rightPrefix k ++ cleanTail k ∈ fullLanguage (k + 1) := by
    rw [← cleanWord_rightSplit]
    exact cleanWord_mem _
  have hz : rightPrefix k ++ markedTail k ∈ fullLanguage (k + 1) :=
    ⟨markedRightTree k, markedRightTree_split k⟩
  have hne : markedTail k ≠ cleanTail k := by
    intro he
    have hl := congrArg List.length he
    rw [markedTail_length, cleanTail_length] at hl
    omega
  have h := (one_word_deletion_capture (fullLanguage (k + 1))
    (rightPrefix k) (markedTail k) (cleanTail k) hw hz hne
    (suffix_replace_language k)).2
  simpa only [deletedLanguage, cleanWord_rightSplit] using h

end KuriyamaMathlib.BracketedDoubling
