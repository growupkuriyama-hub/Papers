import KuriyamaMathlib.Families.BracketedDoubling

/-! Unary wrapping and the singleton-frame characterizations used in
Paper 09 prop:deletion-upper(a,b) and prop:untyped-frames.
Independent of the choice of grammar presentation. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def unaryWrap : Nat → Word Letter → Word Letter
  | 0, w => w
  | k + 1, w => [unaryOpen] ++ unaryWrap k w ++ [unaryClose]

def unaryFrame : Nat → Context Letter
  | 0 => ([], [])
  | k + 1 => (unaryOpen :: (unaryFrame k).1, (unaryFrame k).2 ++ [unaryClose])

theorem unaryWrap_eq (k : Nat) (w : Word Letter) :
    unaryWrap k w = (unaryFrame k).1 ++ w ++ (unaryFrame k).2 := by
  induction k with
  | zero => simp [unaryWrap, unaryFrame]
  | succ k ih =>
    simp only [unaryWrap, unaryFrame, ih, List.singleton_append, List.cons_append, List.nil_append,
      List.append_assoc]

theorem unaryFrame_length (k : Nat) :
    (unaryFrame k).1.length + (unaryFrame k).2.length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unaryFrame, List.length_cons, List.length_append, List.length_singleton, List.length_nil]
    omega

theorem unary_root_iff (i : Nat) (w : Word Letter) :
    [unaryOpen] ++ w ++ [unaryClose] ∈ fullLanguage (i + 1) ↔
      w ∈ fullLanguage i := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | unary child =>
      change [unaryOpen] ++ child.serialize ++ [unaryClose] =
        [unaryOpen] ++ w ++ [unaryClose] at ht
      have he : child.serialize = w :=
        List.append_cancel_left (List.append_cancel_right ht)
      exact ⟨child, he⟩
    | binary l r =>
      change binaryOpen :: (l.serialize ++ r.serialize ++ [binaryClose]) =
        unaryOpen :: (w ++ [unaryClose]) at ht
      cases (List.cons.inj ht).1
  · rintro ⟨t, rfl⟩
    exact ⟨Tree.unary t, rfl⟩

theorem unaryWrap_mem_iff (i k : Nat) (w : Word Letter) :
    unaryWrap k w ∈ fullLanguage (i + k) ↔ w ∈ fullLanguage i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [unaryOpen] ++ unaryWrap k w ++ [unaryClose] ∈
      fullLanguage ((i + k) + 1) ↔ _
    exact (unary_root_iff (i + k) (unaryWrap k w)).trans ih

theorem fullLanguage_singleton_frame (i k : Nat) :
    exemplars (fullLanguage (i + k)) {unaryFrame k} = fullLanguage i := by
  ext w
  constructor
  · intro hw
    have h := hw (unaryFrame k) (by simp)
    rw [← unaryWrap_eq] at h
    exact (unaryWrap_mem_iff i k w).mp h
  · intro hw c hc
    have he : c = unaryFrame k := hc
    subst c
    rw [← unaryWrap_eq]
    exact (unaryWrap_mem_iff i k w).mpr hw

theorem unaryWrap_marked (k : Nat) (w : Word Letter) :
    unaryOpen ∈ unaryWrap (k + 1) w := by
  simp [unaryWrap]

theorem deletedLanguage_inner_frame (i k : Nat) :
    exemplars (deletedLanguage (i + (k + 1))) {unaryFrame (k + 1)} =
      fullLanguage i := by
  ext w
  constructor
  · intro hw
    have h := (hw (unaryFrame (k + 1)) (by simp)).1
    rw [← unaryWrap_eq] at h
    exact (unaryWrap_mem_iff i (k + 1) w).mp h
  · intro hw c hc
    have he : c = unaryFrame (k + 1) := hc
    subst c
    rw [← unaryWrap_eq]
    have hfull := (unaryWrap_mem_iff i (k + 1) w).mpr hw
    exact (deleted_iff_marked hfull).mpr (unaryWrap_marked k w)

theorem deletedLanguage_root_frame (n : Nat) :
    exemplars (deletedLanguage n) {unaryFrame 0} = deletedLanguage n := by
  ext w
  constructor
  · intro h
    simpa [unaryFrame] using h (unaryFrame 0) (by simp)
  · intro h c hc
    have he : c = unaryFrame 0 := hc
    subst c
    simpa [unaryFrame] using h

end KuriyamaMathlib.BracketedDoubling
