import P13.PhysicalInputRead.TwoTrackCounterValue

/-! Functional semantics of a row-wise two-register ALU. The first
component of each row is read-only; the second is the destination. -/
namespace P11.Complexity.WorkTape.TwoTrack.Register

open Counter (value)

inductive Mode where
  | copy | compare | add | subtract

abbrev Row := Bool × Bool

/-- Return (flag, destination bit). The flag is a prior mismatch,
carry or borrow, respectively; copy leaves it unchanged. -/
def cell (mode : Mode) (f a b : Bool) : Bool × Bool :=
  match mode with
  | .copy => (f,a)
  | .compare => (f || xor a b,b)
  | .add => ((a && b) || (f && (a || b)),xor (xor a b) f)
  | .subtract => ((a && !b) || (f && (a || !b)),xor (xor a b) f)

def run (mode : Mode) (f : Bool) : List Row → Bool × List Row
  | [] => (f,[])
  | (a,b)::w =>
    let p := cell mode f a b
    let q := run mode p.1 w
    (q.1,(a,p.2)::q.2)

def left (w : List Row) : List Bool := w.map Prod.fst
def right (w : List Row) : List Bool := w.map Prod.snd

@[simp] theorem run_length (mode : Mode) (f : Bool) (w : List Row) :
    (run mode f w).2.length=w.length := by
  induction w generalizing f with
  | nil => rfl
  | cons ab w ih => rcases ab with ⟨a,b⟩; simp [run,ih]

@[simp] theorem run_left (mode : Mode) (f : Bool) (w : List Row) :
    left (run mode f w).2=left w := by
  induction w generalizing f with
  | nil => rfl
  | cons ab w ih => rcases ab with ⟨a,b⟩; exact congrArg (List.cons a) (ih _)

theorem copy_right (f : Bool) (w : List Row) : right (run .copy f w).2=left w := by
  induction w with
  | nil => rfl
  | cons ab w ih => rcases ab with ⟨a,b⟩; exact congrArg (List.cons a) ih

theorem compare_preserves (f : Bool) (w : List Row) : (run .compare f w).2=w := by
  induction w generalizing f with
  | nil => rfl
  | cons ab w ih => rcases ab with ⟨a,b⟩; simp [run,cell,ih]

theorem compare_flag (f : Bool) (w : List Row) :
    (run .compare f w).1=false ↔ f=false ∧ left w=right w := by
  induction w generalizing f with
  | nil => simp [run,left,right]
  | cons ab w ih =>
    rcases ab with ⟨a,b⟩
    simp only [run,cell,ih,left,right,List.map_cons,List.cons.injEq]
    cases f <;> cases a <;> cases b <;> simp

def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem add_cell (f a b : Bool) :
    bit (cell .add f a b).2+2*bit (cell .add f a b).1=bit a+bit b+bit f := by
  cases f <;> cases a <;> cases b <;> decide

private theorem sub_cell (f a b : Bool) :
    bit (cell .subtract f a b).2+bit a+bit f=bit b+2*bit (cell .subtract f a b).1 := by
  cases f <;> cases a <;> cases b <;> decide

theorem add_value (f : Bool) (w : List Row) :
    value (right (run .add f w).2)+2^w.length*bit (run .add f w).1 =
      value (right w)+value (left w)+bit f := by
  induction w generalizing f with
  | nil => simp [run,value,left,right]
  | cons ab w ih =>
    rcases ab with ⟨a,b⟩
    let p := cell .add f a b
    have hb := add_cell f a b
    have ht := ih p.1
    change bit p.2 + 2*value (right (run .add p.1 w).2) +
      2^(w.length+1)*bit (run .add p.1 w).1 =
        bit b + 2*value (right w) + (bit a+2*value (left w)) + bit f
    rw [pow_succ,Nat.mul_right_comm (2^w.length) 2]
    change bit p.2 + 2*bit p.1 = _ at hb
    omega

theorem subtract_value (f : Bool) (w : List Row) :
    value (right (run .subtract f w).2)+value (left w)+bit f =
      value (right w)+2^w.length*bit (run .subtract f w).1 := by
  induction w generalizing f with
  | nil => simp [run,value,left,right]
  | cons ab w ih =>
    rcases ab with ⟨a,b⟩
    let p := cell .subtract f a b
    have hb := sub_cell f a b
    have ht := ih p.1
    change bit p.2 + 2*value (right (run .subtract p.1 w).2) +
      (bit a+2*value (left w)) + bit f =
        bit b + 2*value (right w) + 2^(w.length+1)*bit (run .subtract p.1 w).1
    rw [pow_succ,Nat.mul_right_comm (2^w.length) 2]
    change bit p.2 + bit a + bit f = bit b+2*bit p.1 at hb
    omega

theorem subtract_borrow_iff (f : Bool) (w : List Row) :
    (run .subtract f w).1=true ↔ value (right w)<value (left w)+bit f := by
  have h := subtract_value f w
  have h₁ := Counter.value_lt (right (run .subtract f w).2)
  have hl : (right (run .subtract f w).2).length=w.length := by simp [right]
  rw [hl] at h₁
  cases hf : (run .subtract f w).1 <;> simp [hf,bit] at h ⊢ <;> omega

end P11.Complexity.WorkTape.TwoTrack.Register
