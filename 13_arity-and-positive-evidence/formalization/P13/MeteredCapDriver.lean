import P13.MeteredCompiledQuery

/-! Turn verified per-rank row bounds into the uniform parameters of
the complete compiler. Finite sums over the fixed cap make the
constants explicit without obscuring the individual local budgets. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open scoped BigOperators

structure RowBounds where
  steps : ℕ→ℕ
  count : ℕ→ℕ
  symbols : ℕ→ℕ

def slotWork (f r B C M D N : ℕ) :=
  ∑ d∈Finset.range (f+1),(passingBudget r f d B (C+1) M D N+(B^f*(B^f)^r)*(r+4)+2)

def nameCount (f r B : ℕ) := B^f*(B^f)^r

def sortCount (row : RowBounds) (f r B : ℕ) := row.count r*nameCount f r B

def oneRankWork (row : RowBounds) (f r B M D N : ℕ) :=
  rankBudget f r
    (sortBudget (row.steps r) (row.count r) (slotWork f r B (row.symbols r) M D N) (nameCount f r B))
    (sortCount row f r B)

def oneRankCount (row : RowBounds) (f r B : ℕ) := f^r*(f*sortCount row f r B)

def totalRankWork (row : RowBounds) (f R B M D N : ℕ) :=
  ∑ r∈Finset.range (R+1),oneRankWork row f r B M D N

def totalRankCount (row : RowBounds) (f R B : ℕ) :=
  ∑ r∈Finset.range (R+1),oneRankCount row f r B

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}
variable (s : PosWord A→ₙ* S) (red : Word A→Work (Word A)) (bs K : List (Word A))
variable (rows : RowProgram A f) (row : RowBounds)

theorem driver_bounded (R B M N : ℕ)
    (hB₀ : 1≤B) (hB : bs.length≤B) (hM : ∀ w∈bs,w.length≤M)
    (hRows : ∀ r≤R,∀ src dst,
      (rows r src dst).steps≤row.steps r ∧ (rows r src dst).value.length≤row.count r ∧
      ∀ p∈(rows r src dst).value, (List.ofFn p.val.body).flatten.length≤row.symbols r)
    (hN : ∀ r≤R,∀ w,w.length≤displayBudget f (row.symbols r+1) M → (red w).steps≤N) :
    ∀ r≤R,(fromRank s red bs K rows r).steps≤totalRankWork row f R B M (mass K) N ∧
      (fromRank s red bs K rows r).value.length≤totalRankCount row f R B := by
  intro r hr
  have step (src : Fin r→Fin f) (dst : Fin f) :
      (fromSort s red bs K rows r src dst).steps≤
        sortBudget (row.steps r) (row.count r) (slotWork f r B (row.symbols r) M (mass K) N)
          (nameCount f r B) ∧
      (fromSort s red bs K rows r src dst).value.length≤sortCount row f r B := by
    obtain ⟨hs,hl,hSymbols⟩ := hRows r hr src dst
    apply fromSort_bounds s red bs K rows r src dst _ _ _ _ ⟨hs,hl⟩
    intro p hp
    have hSym : (List.ofFn p.val.body).flatten.length≤row.symbols r+1 :=
      (hSymbols p hp).trans (Nat.le_succ _)
    have hKeep : M≤(row.symbols r+1)*(M+1) := by
      apply (Nat.le_succ M).trans
      exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.succ_pos _))
    have hCap : displayBudget (dst.val+1) (row.symbols r+1) M≤displayBudget f (row.symbols r+1) M := by
      unfold displayBudget
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ dst.isLt) _
    obtain ⟨hS,hC⟩ := fromRow_bounds s red bs K p B (row.symbols r+1) M N hB₀ hB hM hSym hKeep
      (fun w hw => hN r hr w (hw.trans hCap))
    refine ⟨hS.trans ?_,hC⟩
    unfold slotWork
    exact Finset.single_le_sum (f:=fun d => passingBudget r f d B (row.symbols r+1) M (mass K) N+
      (B^f*(B^f)^r)*(r+4)+2) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le dst.isLt))
  obtain ⟨hS,hC⟩ := fromRank_bounds s red bs K rows r _ _ step
  constructor
  · refine hS.trans ?_
    unfold totalRankWork
    exact Finset.single_le_sum (f:=fun r => oneRankWork row f r B M (mass K) N)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  · refine hC.trans ?_
    unfold totalRankCount
    exact Finset.single_le_sum (f:=fun r => oneRankCount row f r B)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

end P13.MCFG.TupleLearning.NativeLearner.Metered
