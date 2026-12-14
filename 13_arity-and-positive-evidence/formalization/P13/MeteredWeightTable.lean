import P13.WeightedDerivationTable
import P13.DiagnosticSupport.WordWork

/-! Explicit debit for an eager dense min-plus chart. This counts
rule tests, child reads/additions, candidate comparisons and table
cells; a separate bound controls the bit size of finite costs. -/
namespace P13.WeightedDerivation.Meter

open P11.WordWork
open scoped BigOperators

variable {n : ℕ}

def cell (old : Vector (WithTop ℕ) n) (q : Fin n) : List (Rule (Fin n)) → Work (WithTop ℕ)
  | [] => ⟨⊤,1⟩
  | r::rs =>
    let tail := cell old q rs
    if r.head=q then
      ⟨min (ruleCost old r) tail.value, tail.steps+2*r.child.length+4⟩
    else ⟨tail.value,tail.steps+2⟩

theorem cell_exact (old : Vector (WithTop ℕ) n) (q : Fin n) (rs : List (Rule (Fin n))) :
    (cell old q rs).value = (rs.toFinset.filter fun r => r.head=q).inf (ruleCost old) := by
  induction rs with
  | nil => simp [cell]
  | cons r rs ih =>
    by_cases h : r.head=q
    · simp only [cell,h,if_true,ih,List.toFinset_cons,Finset.filter_insert,Finset.inf_insert]
    · simp only [cell,h,if_false,ih,List.toFinset_cons,Finset.filter_insert]

theorem cell_charge (old : Vector (WithTop ℕ) n) (q : Fin n) (rs : List (Rule (Fin n))) (R : ℕ)
    (hR : ∀ r∈rs,r.child.length≤R) : (cell old q rs).steps ≤ 1+rs.length*(2*R+4) := by
  induction rs with
  | nil => simp [cell]
  | cons r rs ih =>
    have h := ih (fun r hr => hR r (List.mem_cons_of_mem _ hr))
    have h1 := hR r List.mem_cons_self
    simp only [cell,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

def meteredLayer (old : Vector (WithTop ℕ) n) (rs : List (Rule (Fin n))) :
    Work (Vector (WithTop ℕ) n) :=
  -- Compute each cell once, and then project value and step count.
  let row := Vector.ofFn fun q => cell old q rs
  ⟨row.map Work.value,1+∑ q : Fin n,(row.get q).steps⟩

theorem meteredLayer_exact (old : Vector (WithTop ℕ) n) (rs : List (Rule (Fin n))) :
    (meteredLayer old rs).value=layer rs.toFinset old := by
  apply Vector.ext
  intro i hi
  simp [meteredLayer,layer,cell_exact]

theorem meteredLayer_charge (old : Vector (WithTop ℕ) n) (rs : List (Rule (Fin n))) (R : ℕ)
    (hR : ∀ r∈rs,r.child.length≤R) :
    (meteredLayer old rs).steps ≤ 1+n*(1+rs.length*(2*R+4)) := by
  apply Nat.add_le_add_left
  calc
    (∑ q : Fin n, ((Vector.ofFn fun q => cell old q rs).get q).steps)
      ≤ ∑ _ : Fin n, (1+rs.length*(2*R+4)) := by
        apply Finset.sum_le_sum
        intro q _
        change ((Vector.ofFn fun q => cell old q rs)[q.val]).steps ≤ _
        rw [Vector.getElem_ofFn]
        exact cell_charge old q rs R hR
    _ = _ := by simp

def run (rs : List (Rule (Fin n))) : ℕ → Work (Vector (WithTop ℕ) n)
  | 0 => ⟨Vector.replicate n ⊤,n+1⟩
  | h+1 =>
    let prev := run rs h
    let curr := meteredLayer prev.value rs
    ⟨curr.value,prev.steps+curr.steps⟩

theorem run_exact (rs : List (Rule (Fin n))) (h : ℕ) :
    (run rs h).value=solve rs.toFinset h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [run,solve,meteredLayer_exact,ih]

theorem run_charge (rs : List (Rule (Fin n))) (h R : ℕ)
    (hR : ∀ r∈rs,r.child.length≤R) :
    (run rs h).steps≤n+1+h*(1+n*(1+rs.length*(2*R+4))) := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    have a := meteredLayer_charge (run rs h).value rs R hR
    simp only [run,Nat.add_mul,Nat.one_mul]
    omega

end P13.WeightedDerivation.Meter
