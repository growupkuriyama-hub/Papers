import P13.LogspaceRuntime.BoundedWorkTape

/-! Close the semantic path from a bounded work-tape machine to the
paper's finite-transition test. The intermediate graph is a Boolean
matrix that can be queried without retaining it. -/
namespace P11.Complexity.WorkTape

open Relation P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.DagReduction.Table

def clock (q n k : ℕ) := size q n k-1
def width (q n k : ℕ) := (clock q n k+1)*size q n k

def dagFirst {q c n k : ℕ} (M : Program q c) : Fin (width q n k) :=
  finProdFinEquiv (0,first q c n k M)

def dagLast (q n k : ℕ) : Fin (width q n k) :=
  finProdFinEquiv (Fin.last (clock q n k),last q n k)

def dagEdge {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Fin (width q n k) → Fin (width q n k) → Bool :=
  Layered.edgeBit (ordinalStep (k:=k) M input) (clock q n k)

theorem dagEdge_ordered {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    {i j : Fin (width q n k)} (h : dagEdge M input i j = true) : i.val < j.val :=
  Layered.edgeBit_ordered _ _ h

theorem dagEdge_acyclic {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (i : Fin (width q n k)) : ¬ TransGen (fun x y => dagEdge M input x y=true) i i := by
  have lift {i j : Fin (width q n k)} (h : TransGen (fun x y => dagEdge M input x y=true) i j) :
      i.val < j.val := by
    induction h with
    | single h => exact dagEdge_ordered M input h
    | tail _ h ih => exact ih.trans (dagEdge_ordered M input h)
  exact fun h => (Nat.lt_irrefl _) (lift h)

theorem dag_reach_iff {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    ReflTransGen (fun i j : Fin (width q n k) => dagEdge M input i j=true)
      (dagFirst M) (dagLast q n k) ↔ Accepts M input k :=
  (machine_iff_ordered_dag M input).2

def emitDag {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (offset : Fin (width q n k * width q n k)) : Bool :=
  Layered.emit (ordinalStep (k:=k) M input) (clock q n k) offset

theorem emitDag_cell {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (i j : Fin (width q n k)) :
    emitDag M input (finProdFinEquiv (i,j)) = dagEdge M input i j :=
  Layered.emit_eq _ _ _ _

/-- Scratch words for one machine-cell computation: the clock
emitter plus three packed work configurations and finite control.
The packed words include the work bits as well as the head positions. -/
abbrev MachineEmitterRegisters (q c n k : ℕ) :=
  let s := size q n k
  Layered.EmitterRegisters s c (s-1) × (Fin 3 → Fin (s+1)) × Fin 16

theorem machine_emit_bits (q c n k b : ℕ) (hs : size q n k ≤ 2^b) (hc : c≤2^b) :
    Fintype.card (MachineEmitterRegisters q c n k) ≤ 2^(18*b+40) := by
  let s := size q n k
  have hp : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  have hx : s+c+(s-1)+2 ≤ 2^(b+2) := by
    change s ≤ 2^b at hs
    rw [pow_add]
    change _ ≤ (2:ℕ)^b*4
    omega
  have hds : s+1 ≤ 2^(b+1) := by
    change s ≤ 2^b at hs
    rw [pow_add]
    change _ ≤ (2:ℕ)^b*2
    omega
  have hl := Layered.emitter_bit_bound s c (s-1) (b+2) hx
  have hh : Fintype.card ((Fin 3 → Fin (s+1)) × Fin 16) = (s+1)^3*16 := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rw [show Fintype.card (MachineEmitterRegisters q c n k) =
      Fintype.card (Layered.EmitterRegisters s c (s-1)) *
        Fintype.card ((Fin 3 → Fin (s+1)) × Fin 16) from Fintype.card_prod _ _,hh]
  calc
    _ ≤ 2^(15*(b+2)+3)*((2^(b+1))^3*16) :=
      Nat.mul_le_mul hl (Nat.mul_le_mul (Nat.pow_le_pow_left hds 3) le_rfl)
    _ = _ := by
      have he : 15*(b+2)+3+((b+1)*3+4) = 18*b+40 := by omega
      rw [show (16:ℕ)=2^4 from rfl, ← pow_mul, ← pow_add (2:ℕ) ((b+1)*3) 4,
        ← pow_add,he]

theorem fixed_program_emitter_space (q c n k ell a r h : ℕ)
    (hq : q≤2^h) (hc : c≤2^h) (hn : n+2≤2^ell) (hk : k+1≤r*ell+a) :
    let b := h+ell+2*(r*ell+a)+2
    Fintype.card (MachineEmitterRegisters q c n k) ≤ 2^(18*b+40) := by
  dsimp only
  exact machine_emit_bits q c n k _ (size_bit_bound q n k ell r a h hq hn hk)
    (hc.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The target transition table. Its edge list is a proof-level finite
index family; the executable emitter below re-scans the machine DAG. -/
def reductionTable {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :=
  cell (edgesOf (dagEdge (k:=k) M input)) (dagFirst M) (dagLast q n k)

theorem not_accepts_iff_condition {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    (¬ Accepts M input k) ↔ TableCondition (reductionTable (k:=k) M input) :=
  (not_congr (dag_reach_iff M input).symm).trans
    (dag_to_table (dagEdge M input) (dagFirst M) (dagLast q n k) (dagEdge_acyclic M input))

theorem accepts_iff_failure {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Accepts M input k ↔ ¬ TableCondition (reductionTable (k:=k) M input) := by
  classical
  exact not_not.symm.trans (not_congr (not_accepts_iff_condition M input))

/-- Compose the two cell emitters without keeping either intermediate
table in memory. The output repeats DAG edge scans as needed. -/
def emitReductionAt {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (offset : Fin ((width q n k+2)*
      (countRead (query (dagEdge (k:=k) M input)) (width q n k*width q n k) 0 0+3))) :
    Fin (width q n k+2) :=
  emitMatrixAt (dagEdge M input) (dagFirst M) (dagLast q n k) offset

theorem emitReduction_cell {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (i : Fin (width q n k+2)) (j : Fin ((edgeList (dagEdge (k:=k) M input)).length+3)) :
    emitReductionAt M input (Fin.cast (by rw [count_matrix]) (finProdFinEquiv (i,j))) =
      reductionTable M input i j :=
  emitMatrixAt_cell _ _ _ i j

/-- The outer matrix scanner and inner machine-cell emitter keep
independent bounded registers. Under binary envelope b the combined
scratch space has an explicit affine bit bound. -/
theorem composed_emitter_bits {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (b : ℕ) (hs : size q n k≤2^b) (hc : c≤2^b) :
    Fintype.card (MatrixEmitterRegisters (width q n k)
      (edgeList (dagEdge (k:=k) M input)).length × MachineEmitterRegisters q c n k) ≤
        2^(70*b+95) := by
  let sz := size q n k
  have hp : 0 < sz := by simp [sz,size]
  have hwidth : width q n k+2 ≤ 2^(2*b+2) := by
    unfold width clock
    rw [Nat.sub_add_cancel hp,pow_add]
    change sz*sz+2 ≤ 2^(2*b)*4
    have hm := Nat.mul_le_mul hs hs
    have h1 : 1 ≤ (2:ℕ)^(2*b) := Nat.one_le_pow _ _ (by decide)
    have he : (2:ℕ)^b*2^b = 2^(2*b) := by rw [← pow_add, Nat.two_mul]
    rw [he] at hm
    change sz*sz≤_ at hm
    omega
  have h₁ := matrix_emit_bits (dagEdge (k:=k) M input) hwidth
  have h₂ := machine_emit_bits q c n k b hs hc
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul h₁ h₂).trans_eq ?_
  rw [← pow_add]
  congr 1
  omega

end P11.Complexity.WorkTape
