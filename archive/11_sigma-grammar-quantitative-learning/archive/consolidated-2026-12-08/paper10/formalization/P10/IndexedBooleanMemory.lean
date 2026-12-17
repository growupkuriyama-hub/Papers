import P10.TwoValueWork
import Mathlib.Tactic.Linarith

namespace P10

/-- An indexed Boolean table. Any equality on abstract states is resolved
at their addresses; the storage is a fixed-length vector. -/
abbrev BoolMemory (n : Nat) := Vector Bool n

def memRead {I : Type} {n : Nat} (addr : I ≃ Fin n) (m : BoolMemory n) (x : I) : Bool :=
  m[(addr x).val]

def memFill {I : Type} {n : Nat} (addr : I ≃ Fin n) (f : I → Bool) : BoolMemory n :=
  Vector.ofFn (fun j => f (addr.symm j))

@[simp] theorem memRead_fill {I : Type} {n : Nat} (addr : I ≃ Fin n) (f : I → Bool) (x : I) :
    memRead addr (memFill addr f) x = f x := by
  simp [memRead,memFill]

def memMark {I : Type} {n : Nat} (addr : I ≃ Fin n) (m : BoolMemory n) (x : I) : BoolMemory n :=
  m.set (addr x) true

theorem memRead_mark {I : Type} [DecidableEq I] {n : Nat}
    (addr : I ≃ Fin n) (m : BoolMemory n) (x y : I) :
    memRead addr (memMark addr m x) y = true ↔ y = x ∨ memRead addr m y = true := by
  by_cases h : y=x
  · subst y
    simp [memRead,memMark]
  · have hi : (addr y).val ≠ (addr x).val := fun e => h (addr.injective (Fin.ext e))
    simp [memRead,memMark,h,hi,hi.symm,Vector.getElem_set]

def memScatter {I : Type} {n : Nat} (addr : I ≃ Fin n)
    (cells : BoolMemory n) (writes : List (Option I)) : BoolMemory n :=
  writes.foldl (fun cells dest => match dest with | none => cells | some x => memMark addr cells x) cells

theorem memRead_scatter {I : Type} [DecidableEq I] {n : Nat} (addr : I ≃ Fin n)
    (cells : BoolMemory n) (writes : List (Option I)) (x : I) :
    memRead addr (memScatter addr cells writes) x = true ↔
      memRead addr cells x = true ∨ some x ∈ writes := by
  induction writes generalizing cells with
  | nil => simp [memScatter]
  | cons w ws ih =>
    cases w with
    | none => simpa only [memScatter,List.foldl_cons,List.mem_cons,reduceCtorEq,false_or] using ih cells
    | some y =>
      change memRead addr (memScatter addr (memMark addr cells y) ws) x = true ↔ _
      rw [ih,memRead_mark]
      simp only [List.mem_cons,Option.some.injEq]
      tauto

/-- Stable snapshot update by scanning each possible move from every indexed
source. The output of a source is not read during the same round. -/
def orbitWrites {I : Type} {n : Nat} (addr : I ≃ Fin n) (moves : List (I → I))
    (old : BoolMemory n) : List (Option I) :=
  (List.ofFn addr.symm).flatMap (fun y => moves.map
    (fun f => if memRead addr old y then some (f y) else none))

@[simp] theorem orbitWrites_length {I : Type} {n : Nat} (addr : I ≃ Fin n)
    (moves : List (I → I)) (old : BoolMemory n) :
    (orbitWrites addr moves old).length = n*moves.length := by
  simp [orbitWrites,List.length_flatMap,List.map_ofFn,Function.comp_def,List.ofFn_const]

def scatterOrbitPass {I : Type} {n : Nat} (addr : I ≃ Fin n) (moves : List (I → I))
    (old : BoolMemory n) : BoolMemory n :=
  memScatter addr old (orbitWrites addr moves old)

theorem scatterOrbitPass_exact {I : Type} [DecidableEq I] {n : Nat}
    (addr : I ≃ Fin n) (moves : List (I → I)) (old : BoolMemory n) (x : I) :
    memRead addr (scatterOrbitPass addr moves old) x = true ↔
      memRead addr old x = true ∨ ∃ f ∈ moves, ∃ y, memRead addr old y = true ∧ f y = x := by
  rw [scatterOrbitPass,memRead_scatter]
  have h : some x ∈ orbitWrites addr moves old ↔
      ∃ f ∈ moves, ∃ y, memRead addr old y = true ∧ f y = x := by
    constructor
    · intro hm
      obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hm
      obtain ⟨f,hf,he⟩ := List.mem_map.mp hy
      by_cases hb : memRead addr old y = true
      · exact ⟨f,hf,y,hb,by simpa [hb] using he⟩
      · simp [hb] at he
    · rintro ⟨f,hf,y,hb,he⟩
      refine List.mem_flatMap.mpr ⟨y,List.mem_ofFn.mpr ⟨addr y,addr.symm_apply_apply y⟩,?_⟩
      exact List.mem_map.mpr ⟨f,hf,by simp [hb,he]⟩
  rw [h]

def scatterOrbitRounds {I : Type} {n : Nat} (addr : I ≃ Fin n) (moves : List (I → I))
    (seed : BoolMemory n) : Nat → BoolMemory n
  | 0 => seed
  | k+1 => scatterOrbitPass addr moves (scatterOrbitRounds addr moves seed k)

theorem read_scatterOrbitRounds {I : Type} [DecidableEq I] {n : Nat}
    (addr : I ≃ Fin n) (moves : List (I → I)) (z x : I) (k : Nat) :
    memRead addr (scatterOrbitRounds addr moves (memFill addr (fun y => decide (y=z))) k) x = true ↔
      x ∈ reachStage moves z k := by
  induction k generalizing x with
  | zero => simp [scatterOrbitRounds,reachStage]
  | succ k ih =>
    rw [scatterOrbitRounds,scatterOrbitPass_exact]
    change _ ↔ x ∈ reachStep moves (reachStage moves z k)
    rw [mem_reachStep,ih]
    simp only [ih]

/-- In the two-buffer memory model a round copies n flags, then charges one
source read and at most one flag write per attempted transition. Addressing
and evaluating a transition are charged separately by its implementation. -/
def scatterMemoryCost (n moveCount rounds : Nat) : Nat :=
  n + rounds * (2*n + 2*(n*moveCount))

theorem scatterMemoryCost_bound (n moveCount : Nat) :
    scatterMemoryCost n moveCount n ≤ 5*(n+1)^2*(moveCount+1) := by
  unfold scatterMemoryCost
  have h : n ≤ (n+1)^2 := by nlinarith
  have h2 : n*n ≤ (n+1)^2 := by nlinarith
  have ht := Nat.mul_le_mul_right moveCount h2
  nlinarith


def meteredOrbitRounds {I : Type} {n : Nat} (addr : I ≃ Fin n) (moves : List (I → I))
    (seed : BoolMemory n) : Nat → BoolMemory n × Nat
  | 0 => (seed,n)
  | k+1 =>
    let old := meteredOrbitRounds addr moves seed k
    let writes := orbitWrites addr moves old.1
    (memScatter addr old.1 writes,old.2+2*n+2*writes.length)

theorem meteredOrbitRounds_exact {I : Type} {n : Nat} (addr : I ≃ Fin n) (moves : List (I → I))
    (seed : BoolMemory n) (k : Nat) :
    meteredOrbitRounds addr moves seed k =
      (scatterOrbitRounds addr moves seed k,scatterMemoryCost n moves.length k) := by
  induction k with
  | zero => simp [meteredOrbitRounds,scatterOrbitRounds,scatterMemoryCost]
  | succ k ih =>
    simp only [meteredOrbitRounds,scatterOrbitRounds,scatterOrbitPass,ih,orbitWrites_length,scatterMemoryCost]
    congr 1
    ring

end P10
