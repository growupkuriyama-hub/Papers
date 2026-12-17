import P10.BooleanSquares

namespace P10
open scoped BigOperators

def boolGroup (b : Bool) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if b then 1 else 0)

def groupBool (a : Multiplicative (ZMod 2)) : Bool :=
  decide (a.toAdd = 1)

theorem boolGroup_xor (b c : Bool) : boolGroup (b ^^ c) = boolGroup b * boolGroup c := by
  cases b <;> cases c <;> decide

@[simp] theorem groupBool_boolGroup (b : Bool) : groupBool (boolGroup b) = b := by
  cases b <;> decide

@[simp] theorem boolGroup_groupBool (a : Multiplicative (ZMod 2)) : boolGroup (groupBool a) = a := by
  have h : ∀ z : ZMod 2, boolGroup (groupBool (Multiplicative.ofAdd z)) = Multiplicative.ofAdd z := by
    decide
  exact h a.toAdd

theorem boolGroup_lin_value {n : Nat} (m v : Fin n → Bool) :
    boolGroup (BoolLinValue m v) = ∏ i, if m i then boolGroup (v i) else 1 := by
  induction n with
  | zero => simp [BoolLinValue,boolGroup]
  | succ n ih =>
    rw [BoolLinValue,boolGroup_xor,Fin.prod_univ_succ,ih]
    congr 1
    cases h : m 0 <;> simp [h,boolGroup]

def BoolOperationView {n : Nat} (f : (Fin n → Multiplicative (ZMod 2)) → Multiplicative (ZMod 2))
    (v : Fin n → Bool) : Bool := groupBool (f (fun i => boolGroup (v i)))

theorem affine_operation_of_bool_view {n : Nat}
    (f : (Fin n → Multiplicative (ZMod 2)) → Multiplicative (ZMod 2))
    (h : BoolVectorAffine (BoolOperationView f)) :
    ∃ (offset : Multiplicative (ZMod 2)) (m : Fin n → Bool),
       ∀ v, f v = offset * ∏ i, if m i then v i else 1 := by
  obtain ⟨b,m,h⟩ := h
  refine ⟨boolGroup b,m,?_⟩
  intro v
  have he := congrArg boolGroup (h (fun i => groupBool (v i)))
  simpa [BoolOperationView,boolGroup_xor,boolGroup_lin_value] using he

theorem nonaffine_observer_has_binary_boolean_restriction {S : Signature.{0}}
    (a : Algebra S (Multiplicative (ZMod 2))) (h : ¬ BooleanAffine a) :
    ∃ (f : S.Symbol) (i j : Fin (S.arity f)) (v : Fin (S.arity f) → Bool),
      i ≠ j ∧ BinaryAndWithPolarity
        (fun x y => BoolOperationView (a.op f) (boolWrite (boolWrite v i x) j y)) := by
  classical
  have hf : ∃ f, ¬ BoolVectorAffine (BoolOperationView (a.op f)) := by
    by_contra hh
    apply h
    intro f
    apply affine_operation_of_bool_view
    by_contra hn
    exact hh ⟨f,hn⟩
  obtain ⟨f,hf⟩ := hf
  obtain ⟨i,j,v,hij,hb⟩ := bool_nonaffine_binary_restriction _ hf
  exact ⟨f,i,j,v,hij,(binary_nonaffine_iff_and_with_polarity _).mp hb⟩

end P10
