import P13.CappedDisplayBound

/-! Word-level semantics of moving a terminal block to a private child
adapter. Slot names here are occurrence identifiers, so prefix and suffix
updates do not silently act on another occurrence. The construction of the
private unary grammar rules is a separate lifting step. -/
namespace P13.CappedComponentNormalize

open P13.CappedDisplayBound
variable {A I : Type}

/-- The maximal terminal run just before the next slot. -/
abbrev Entry (A I : Type) := List A × I

def kept : List A → List A
  | [] => []
  | a :: _ => [a]

def heads (es : List (Entry A I)) : List (Token A I) :=
  es.flatMap fun (w,i) => w.head?.toList.map Token.letter ++ [.slot i]

def source (es : List (Entry A I)) (value : I → List A) : List A :=
  es.flatMap fun (w,i) => w ++ value i

/-- A distinct payload is stored for each slot occurrence. -/
def payload (es : List (Entry A I)) (value : I → List A) : List (List A) :=
  es.map fun (w,i) => w.drop 1 ++ value i

def filled (es : List (Entry A I)) (value : I → List A) : List A :=
  es.flatMap fun (w,i) => kept w ++ (w.drop 1 ++ value i)

theorem kept_split (w v : List A) : kept w ++ (w.drop 1 ++ v) = w ++ v := by
  cases w <;> rfl

theorem filled_exact (es : List (Entry A I)) (value : I → List A) :
    filled es value = source es value := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [filled,source,List.flatMap_cons,kept_split,ih]

theorem heads_slots (es : List (Entry A I)) : slots (heads es) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨w,i⟩ := e
    cases w <;> change 1 + slots (heads es) = es.length + 1 <;> omega

theorem heads_solitary (es : List (Entry A I)) (z : Option A) :
    solitary (heads es ++ z.toList.map Token.letter) := by
  induction es with
  | nil =>
    cases z <;> trivial
  | cons e es ih =>
    obtain ⟨w,i⟩ := e
    cases w with
    | nil => exact ih
    | cons a w => exact ih

/-- For a trailing run after a variable, keep its last letter, and feed
the preceding letters into the suffix of that last variable. -/
theorem trailing_split (w v : List A) :
    (v ++ w.dropLast) ++ w.getLast?.toList = v ++ w := by
  rw [List.append_assoc]
  congr 1
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      change a :: ((b::w).dropLast ++ (b::w).getLast?.toList) = a::b::w
      rw [ih]

/-- A component without variables is handled outside its defining rule:
the head retains the first letter and the remaining suffix is restored
above the rule. In particular the empty component stays empty. -/
theorem variable_free_split (w : List A) :
    kept w ++ w.drop 1 = w := by
  simpa only [List.append_nil] using kept_split w []

/-- The last slot carries both the prefix and suffix buffers. The
variable-free case refers to the value after its separate head adapter. -/
def adapted (value : I → List A) (suffix : List A) : List (Entry A I) → List A
  | [] => kept suffix ++ suffix.drop 1
  | [(w,i)] =>
    kept w ++ ((w.drop 1 ++ value i) ++ suffix.dropLast) ++ suffix.getLast?.toList
  | (w,i) :: b :: es =>
    (kept w ++ (w.drop 1 ++ value i)) ++ adapted value suffix (b :: es)

theorem adapted_exact (value : I → List A) (suffix : List A) (es : List (Entry A I)) :
    adapted value suffix es = source es value ++ suffix := by
  match es with
  | [] => simpa only [adapted, source, List.flatMap_nil, List.nil_append] using
      variable_free_split suffix
  | [(w,i)] =>
    rw [adapted, List.append_assoc, trailing_split, ← List.append_assoc, kept_split]
    simp [source]
  | (w,i) :: b :: es =>
    rw [adapted, kept_split, adapted_exact value suffix (b::es)]
    simp [source,List.append_assoc]

theorem kept_empty_iff (w : List A) : kept w = [] ↔ w = [] := by
  cases w <;> simp [kept]

end P13.CappedComponentNormalize
