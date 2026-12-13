import P13.MCFGMarkedBudget
import P13.MCFGRecordCore

/-! Realize clipping by distributing the moved copies to a marked
head. Plain material can include inserted components and exterior
words. A row is ordered by the global word, not by the derivation. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A S : Type*} [Semigroup S]

inductive RunCell (A : Type*) where
  | plain (w : Word A)
  | donor (left : Word A) (extra : ℕ) (right : Word A)

def RunCell.word (a : Word A) (raw : Bool) : RunCell A → Word A
  | .plain w => w
  | .donor l n r => l*a^((if raw then n else 0)+1)*r

def RunCell.moved : RunCell A → ℕ
  | .plain _ => 0
  | .donor _ n _ => n

def body (a : Word A) (raw : Bool) (cs : List (RunCell A)) : Word A :=
  (cs.map (RunCell.word a raw)).prod

def moved (cs : List (RunCell A)) : ℕ := (cs.map RunCell.moved).sum

private theorem append_pos (y : PosWord A) (z : Word A) : y.val*z≠1 := by
  intro he
  have hl := congrArg FreeMonoid.length he
  simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
  exact y.property (FreeMonoid.length_eq_zero.mp (by omega))

def Clip.cell {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) : RunCell A :=
  if c.copies=0 then .plain (FreeMonoid.ofList (c.left++c.right))
  else .donor (FreeMonoid.ofList c.left) c.moved (FreeMonoid.ofList c.right)

theorem Clip.cell_raw {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) :
    c.cell.word a.val true = FreeMonoid.ofList (((a.val^n).toList.drop i).take k) := by
  by_cases h : c.copies=0
  · have he := c.spells
    rw [h,pow_zero,FreeMonoid.toList_one,List.append_nil] at he
    rw [he,Clip.cell,if_pos h,RunCell.word]
  · have hc : c.moved+1=c.copies := by unfold Clip.moved; omega
    rw [Clip.cell,if_neg h,RunCell.word,if_pos rfl,hc,c.spells]
    simp only [FreeMonoid.ofList_append,FreeMonoid.ofList_toList]

theorem Clip.cell_kept {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) :
    c.cell.word a.val false = FreeMonoid.ofList c.kept := by
  by_cases h : c.copies=0
  · simp only [Clip.cell,h,if_true,RunCell.word,Clip.kept,List.append_nil]
  · simp only [Clip.cell,h,if_false,RunCell.word,Clip.kept,Bool.false_eq_true,
      zero_add,pow_one,FreeMonoid.ofList_append,FreeMonoid.ofList_toList]

theorem Clip.cell_moved {a : PosWord A} {n i k : ℕ} (c : Clip a n i k) :
    c.cell.moved = c.moved := by
  by_cases h : c.copies=0 <;> simp [Clip.cell,RunCell.moved,Clip.moved,h]

theorem body_length (a : Word A) (cs : List (RunCell A)) :
    (body a true cs).length = (body a false cs).length+a.length*moved cs := by
  induction cs with
  | nil => simp [body,moved]
  | cons c cs ih =>
    cases c <;>
      simp only [body,moved,List.map_cons,List.prod_cons,List.sum_cons,FreeMonoid.length_mul,
        RunCell.word,RunCell.moved,Bool.false_eq_true,if_true,if_false,zero_add,
        len_pow,Nat.mul_add] at ih ⊢ <;> omega

/-- Realizes any ordered row of clipped stretches by repeated
application of the two-hole move on the whole word. The prefix
can start with the three protected copies. It grows through
each retained stretch and each untouched piece. -/
theorem gather_cells {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (a : PosWord A) (idem : s a*s a=s a)
    (occurs : ∃ l r : Word A, l*a.val^4*r∈L)
    (passed : PosWord A) (p : ℕ) (cs : List (RunCell A)) :
    Mirrors L (a.val^(p+1)*passed.val*body a.val true cs)
      (a.val^(p+moved cs+1)*passed.val*body a.val false cs) := by
  constructor
  · simp only [FreeMonoid.length_mul,body_length,len_pow,Nat.mul_add]
    omega
  · induction cs generalizing p passed with
    | nil =>
      simpa only [moved,List.map_nil,List.sum_nil,Nat.add_zero,body] using
        WordDist.refl (L:=L) (a.val^(p+1)*passed.val*body a.val false [])
    | cons c cs ih =>
      cases c with
      | plain w =>
        let y : PosWord A := ⟨passed.val*w,append_pos passed w⟩
        simpa only [y,body,moved,List.map_cons,List.prod_cons,List.sum_cons,
          RunCell.word,RunCell.moved,zero_add,mul_assoc] using ih y p
      | donor l k r =>
        let y : PosWord A := ⟨passed.val*l,append_pos passed l⟩
        let z : PosWord A := ⟨y.val*(a.val*r),append_pos y (a.val*r)⟩
        have hOne := (collect_copies hL a idem occurs y p 0 k).append_right
          (r*body a.val true cs)
        rw [zero_add,pow_one] at hOne
        have hRest := ih z (p+k)
        have hStep : WordDist L (a.val^(p+1)*passed.val*body a.val true (.donor l k r::cs))
            (a.val^(p+k+1)*z.val*body a.val true cs) := by
          simpa only [y,z,body,RunCell.word,List.map_cons,List.prod_cons,if_true,mul_assoc]
            using hOne
        simpa only [y,z,body,moved,RunCell.word,RunCell.moved,List.map_cons,List.prod_cons,
          List.sum_cons,Bool.false_eq_true,if_false,zero_add,pow_one,Nat.add_assoc,mul_assoc]
          using hStep.trans hRest


/-- A source run's collected data. Protected material is not part
of the donor cells. Each run keeps the three copies after its head
and the last marked copy as distinguished unchanged pieces. -/
structure RunRow (A : Type*) where
  block : PosWord A
  cells : List (RunCell A)

def RunRow.render (r : RunRow A) (raw : Bool) : Word A :=
  r.block.val^((if raw then 0 else moved r.cells)+1) *
    r.block.val^3 * body r.block.val raw r.cells * r.block.val

theorem RunRow.gather {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (r : RunRow A) (idem : s r.block*s r.block=s r.block)
    (occurs : ∃ p q : Word A, p*r.block.val^4*q∈L) :
    Mirrors L (r.render true) (r.render false) := by
  let y : PosWord A := ⟨r.block.val^3,by
    intro h
    have hlen := congrArg FreeMonoid.length h
    rw [len_pow,FreeMonoid.length_one] at hlen
    exact r.block.property (FreeMonoid.length_eq_zero.mp (by omega))⟩
  have h := gather_cells hL r.block idem occurs y 0 r.cells
  exact ⟨by
    simp only [RunRow.render,Bool.false_eq_true,if_true,if_false,zero_add,
      FreeMonoid.length_mul] at h ⊢
    exact congrArg (· +r.block.val.length) (by
      simpa only [y,FreeMonoid.length_mul] using h.length_eq),
    by simpa only [RunRow.render,y,Bool.false_eq_true,if_true,if_false,zero_add]
      using h.dist.append_right r.block.val⟩

inductive RunSection (A : Type*) where
  | untouched (w : Word A)
  | row (r : RunRow A)

def RunSection.render (raw : Bool) : RunSection A → Word A
  | .untouched w => w
  | .row r => r.render raw

def runSpelling (raw : Bool) (parts : List (RunSection A)) : Word A :=
  (parts.map (RunSection.render raw)).prod

/-- Every run can be treated independently. The witness for its
fourth power is in the original completion; earlier transfer
steps need not themselves pass the tests. -/
theorem gather_sections {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (parts : List (RunSection A))
    (ok : ∀ r, .row r∈parts →
      s r.block*s r.block=s r.block ∧ (∃ p q : Word A, p*r.block.val^4*q∈L)) :
    Mirrors L (runSpelling true parts) (runSpelling false parts) := by
  induction parts with
  | nil => exact .refl _ _
  | cons x xs ih =>
    have hRest := ih (fun r hr => ok r (List.mem_cons_of_mem _ hr))
    have hHead : Mirrors L (x.render true) (x.render false) := by
      cases x with
      | untouched w => exact .refl _ _
      | row r =>
        obtain ⟨idem,occurs⟩ := ok r List.mem_cons_self
        exact r.gather hL idem occurs
    exact hHead.mul hRest

end P13.MCFG.Record
