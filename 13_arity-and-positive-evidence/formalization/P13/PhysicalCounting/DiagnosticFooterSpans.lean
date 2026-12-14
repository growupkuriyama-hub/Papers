import P13.PhysicalCounting.DiagnosticReadUnaryField
import P13.PhysicalCounting.DiagnosticTableFooter

/-! The three unary fields in the literal footer satisfy the actual
physical scanner's span preconditions. The table prefix remains
at the same numeric addresses as the unadorned payload. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

def listInput (xs : List Bool) (i : Fin xs.length) : Bool := xs[i.val]?.getD false

theorem unary_span_append (pre post : List Bool) (k : ℕ) :
    UnaryInputSpan (listInput (pre++(false::List.replicate k true)++post)) (pre.length+1) k := by
  let mid := false::List.replicate k true
  refine ⟨by omega,?_,?_,?_⟩
  · simp [mid]
    omega
  · change ((pre++mid++post)[(pre.length+1)-1]?).getD false=false
    rw [List.getElem?_append_left (by simp [mid]),List.getElem?_append_right (by omega)]
    have he : pre.length+1-1-pre.length=0 := by omega
    rw [he]
    rfl
  · intro j hj hJ _
    change ((pre++mid++post)[j-1]?).getD false=true
    rw [List.getElem?_append_left (by simp [mid]; omega),List.getElem?_append_right (by omega)]
    have he : j-1-pre.length=(j-2-pre.length)+1 := by omega
    rw [he]
    change (((false::List.replicate k true)[(j-2-pre.length)+1]?).getD false)=true
    rw [List.getElem?_cons_succ,List.getElem?_replicate_of_lt (by omega)]
    rfl

def footerInput (d : TableFooter) := listInput (encodeTableFooter d)

def sepStates (d : TableFooter) : ℕ := d.payload.length+1
def sepAlphabet (d : TableFooter) : ℕ := sepStates d+d.states+1
def sepWidth (d : TableFooter) : ℕ := sepAlphabet d+d.alphabet+1

theorem footer_length (d : TableFooter) : (encodeTableFooter d).length=sepWidth d+d.bits := by
  rw [encode_table_footer_prefix]
  simp only [List.length_append,List.length_cons,List.length_replicate,sepWidth,sepAlphabet,sepStates]
  omega

theorem footer_spans (d : TableFooter) :
    UnaryInputSpan (footerInput d) (sepStates d) d.states ∧
    UnaryInputSpan (footerInput d) (sepAlphabet d) d.alphabet ∧
    UnaryInputSpan (footerInput d) (sepWidth d) d.bits := by
  unfold footerInput
  rw [encode_table_footer_prefix]
  constructor
  · have h := unary_span_append d.payload
      ((false::List.replicate d.alphabet true)++(false::List.replicate d.bits true)) d.states
    rw [←List.append_assoc] at h
    exact h
  · constructor
    · have h := unary_span_append (d.payload++(false::List.replicate d.states true))
        (false::List.replicate d.bits true) d.alphabet
      have he : (d.payload++(false::List.replicate d.states true)).length+1=sepAlphabet d := by
        simp only [List.length_append,List.length_cons,List.length_replicate,sepAlphabet,sepStates]
        omega
      simpa only [he] using h
    · have h := unary_span_append (d.payload++(false::List.replicate d.states true)++
        (false::List.replicate d.alphabet true)) [] d.bits
      have he : (d.payload++(false::List.replicate d.states true)++
          (false::List.replicate d.alphabet true)).length+1=sepWidth d := by
        simp only [List.length_append,List.length_cons,List.length_replicate,sepWidth,sepAlphabet,sepStates]
        omega
      rw [List.append_nil,he] at h
      exact h

theorem footer_keeps_bit (d : TableFooter) (i : Fin d.payload.length)
    (j : Fin (encodeTableFooter d).length) (hj : j.val=i.val) :
    footerInput d j=listInput d.payload i := by
  unfold footerInput listInput
  simp only [hj]
  rw [encode_table_footer_prefix]
  have h := i.isLt
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left h]

end P13.Diagnostics.Indexed.PhysicalAdapter
