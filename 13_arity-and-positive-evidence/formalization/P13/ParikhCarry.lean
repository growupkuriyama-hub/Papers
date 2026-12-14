import P13.ParikhLinearCoefficients

/-! Least-significant-bit-first arithmetic for the finite linear
code recognizer. Each column records the aggregate contribution
of its chosen coefficient bits and one actual output bit. -/
namespace P13.Parikh.Carry

structure Column where
  input : ℕ
  output : Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bit_le (b : Bool) : bit b≤1 := by cases b <;> decide

def read (f : Column→ℕ) : List Column → ℕ
  | [] => 0
  | d::ds => f d+2*read f ds

inductive Path : ℕ → List Column → ℕ → Prop
  | nil (q : ℕ) : Path q [] q
  | step {q r t : ℕ} {d : Column} {ds : List Column} :
      q+d.input=bit d.output+2*r → Path r ds t → Path q (d::ds) t

theorem value_exact (q : ℕ) (ds : List Column) (t : ℕ) :
    Path q ds t ↔ q+read Column.input ds=read (fun d => bit d.output) ds+2^ds.length*t := by
  induction ds generalizing q with
  | nil =>
    refine ⟨fun h => ?_,fun h => ?_⟩
    · cases h
      simp [read]
    · simp only [read,List.length_nil,pow_zero,zero_add,add_zero,one_mul] at h
      subst t
      exact .nil _
  | cons d ds ih =>
    constructor
    · intro h
      cases h with
      | @step _ r _ _ _ he hP =>
        have hTail := (ih r).mp hP
        rw [read,read,List.length_cons,pow_succ',Nat.mul_assoc]
        omega
    · intro h
      let b := bit d.output
      have hb : b≤1 := bit_le d.output
      have hx : q+d.input+2*read Column.input ds =
          b+2*(read (fun d => bit d.output) ds + 2^ds.length*t) := by
        simp only [read,List.length_cons,pow_succ',Nat.mul_assoc,Nat.mul_add] at h
        simp only [b,Nat.mul_add]
        omega
      let r := (q+d.input-b)/2
      have hR : q+d.input=b+2*r := by
        change q+d.input=b+2*((q+d.input-b)/2)
        omega
      have hTail : r+read Column.input ds=read (fun d => bit d.output) ds+2^ds.length*t := by
        omega
      exact .step hR ((ih r).mpr hTail)

def Bounded (B : ℕ) : ℕ → List Column → ℕ → Prop
  | q, [], t => q=t ∧ q≤B
  | q, d::ds, t => q≤B ∧ ∃ r, q+d.input=bit d.output+2*r ∧ Bounded B r ds t

theorem bounded_of_path {q t : ℕ} {ds : List Column} (h : Path q ds t) {B : ℕ}
    (hQ : q≤B) (hIn : ∀ d∈ds,d.input≤B) : Bounded B q ds t := by
  induction h with
  | nil => exact ⟨rfl,hQ⟩
  | @step q r t d ds hE hT ih =>
    have hI := hIn d List.mem_cons_self
    have hR : r≤B := by omega
    exact ⟨hQ,r,hE,ih hR (fun d hd => hIn d (List.mem_cons_of_mem _ hd))⟩

theorem path_of_bounded {q t B : ℕ} {ds : List Column} (h : Bounded B q ds t) : Path q ds t := by
  induction ds generalizing q with
  | nil => obtain ⟨rfl,_⟩ := h; exact .nil _
  | cons d ds ih =>
    obtain ⟨_,r,hR,hP⟩ := h
    exact .step hR (ih hP)

end P13.Parikh.Carry
