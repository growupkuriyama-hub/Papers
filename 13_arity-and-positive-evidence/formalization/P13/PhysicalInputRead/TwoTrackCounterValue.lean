import P13.PhysicalInputRead.TwoTrackCompiler

/-! Fixed-width binary counters. A single ripple implementation treats
carry (increment) and borrow (decrement), including width zero. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

def value : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 1 else 0)+2*value w

def ripple (carry : Bool) : List Bool → Bool × List Bool
  | [] => (true,[])
  | b::w =>
    if b=carry then ((ripple carry w).1,(!carry)::(ripple carry w).2)
    else (false,carry::w)

theorem length_ripple (carry : Bool) (w : List Bool) : (ripple carry w).2.length=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases h : b=carry <;> simp [ripple,h,ih]

theorem value_lt (w : List Bool) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,pow_succ]
    cases b <;> simp only [value,Bool.false_eq_true,if_false,if_true] <;> omega

theorem increment_value (w : List Bool) :
    value (ripple true w).2 + (if (ripple true w).1 then 2^w.length else 0) = value w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false => simp [ripple,value]; omega
    | true =>
      cases h : (ripple true w).1 <;> simp [ripple,value,h,pow_succ] at ih ⊢ <;> omega

theorem decrement_value (w : List Bool) :
    value (ripple false w).2+1 = value w + (if (ripple false w).1 then 2^w.length else 0) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false =>
      cases h : (ripple false w).1 <;> simp [ripple,value,h,pow_succ] at ih ⊢ <;> omega
    | true => simp [ripple,value]; omega

theorem increment_wrap_iff (w : List Bool) :
    (ripple true w).1=true ↔ value w+1=2^w.length := by
  have hx := increment_value w
  have hw := value_lt w
  have hv := value_lt (ripple true w).2
  rw [length_ripple] at hv
  cases h : (ripple true w).1 <;> simp [h] at hx ⊢ <;> omega

theorem decrement_wrap_iff (w : List Bool) :
    (ripple false w).1=true ↔ value w=0 := by
  have hx := decrement_value w
  have hw := value_lt w
  have hv := value_lt (ripple false w).2
  rw [length_ripple] at hv
  cases h : (ripple false w).1 <;> simp [h] at hx ⊢ <;> omega

end P11.Complexity.WorkTape.TwoTrack.Counter
