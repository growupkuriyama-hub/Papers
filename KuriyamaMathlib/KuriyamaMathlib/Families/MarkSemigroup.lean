import KuriyamaMathlib.Families.MarkObservation

/-! The genuine two-element semigroup U_1 (as opposed to the
three-element fresh-identity extension). This bridges the concrete
Bool observer to the shared finite-semigroup interface. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

inductive MarkValue where
  | plain | marked
  deriving DecidableEq, Fintype, Repr

def MarkValue.toBool : MarkValue → Bool
  | .plain => false
  | .marked => true

def MarkValue.mul : MarkValue → MarkValue → MarkValue
  | .plain, b => b
  | .marked, _ => .marked

instance : Semigroup MarkValue where
  mul := MarkValue.mul
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

def markValueLetter (a : Letter) : MarkValue :=
  if markLetter a then .marked else .plain

def markTyping : FiniteSemigroupTyping Letter MarkValue where
  letter := markValueLetter
  onto := by
    intro s
    cases s with
    | plain => exact ⟨Letter.leaf, [], rfl⟩
    | marked => exact ⟨unaryOpen, [], rfl⟩

theorem MarkValue.toBool_mul (a b : MarkValue) :
    (a*b).toBool = (a.toBool || b.toBool) := by
  cases a <;> cases b <;> rfl

theorem markValueLetter_bool (a : Letter) :
    (markValueLetter a).toBool = markLetter a := by
  cases a <;> rfl

theorem mark_map_freshMul (a b : Option MarkValue) :
    (freshMul a b).map MarkValue.toBool =
      markMul (a.map MarkValue.toBool) (b.map MarkValue.toBool) := by
  cases a <;> cases b <;> simp [freshMul,markMul,MarkValue.toBool_mul]

theorem markTyping_eval (w : Word Letter) :
    (markTyping.eval w).map MarkValue.toBool = markObs w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (markTyping.eval ([a] ++ w)).map MarkValue.toBool = markObs ([a] ++ w)
    rw [FiniteSemigroupTyping.eval_append,mark_map_freshMul,ih,markObs_append]
    have h : (markTyping.eval [a]).map MarkValue.toBool = markObs [a] := by
      cases a <;> rfl
    rw [h]

theorem markTyping_card : Fintype.card MarkValue = 2 := by decide

end KuriyamaMathlib.BracketedDoubling
