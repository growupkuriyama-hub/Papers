import P13.MeteredQueryInventory
import P13.MeteredClauseDedup
import P13.OrdinaryTuplePool

/-! The ordinary operator's finite name pool is built from the actual
list of sample words. Repeated input, spelled substrings, empty words,
and list-cell cost are all handled by the same program. -/
namespace P13.MCFG.TupleLearning.Candidates

open P11.FixedTyping P11.WordWork
open P13.MCFG.QueryChart

variable {A : Type*} [DecidableEq A]

local instance meteredObservedWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def mass (K : List (Word A)) : ℕ := (K.map (fun w => w.length+1)).sum

omit [DecidableEq A] in
theorem mass_length (K : List (Word A)) : K.length≤mass K := by
  induction K with
  | nil => exact Nat.zero_le _
  | cons w ys ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

omit [DecidableEq A] in
theorem member_length_le_mass {K : List (Word A)} {w : Word A} (h : w∈K) : w.length≤mass K := by
  induction K with
  | nil => contradiction
  | cons a ys ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.mem_cons] at *
    rcases h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

def rawPool (K : List (Word A)) : Work (List (Word A)) :=
  P11.WordWork.flatMap inventoryWords K

theorem rawPool_exact (K : List (Word A)) (w : Word A) :
    w∈(rawPool K).value ↔ w∈pool K.toFinset := by
  unfold rawPool pool
  rw [flatMap_value,List.mem_flatMap,Finset.mem_biUnion]
  simp only [List.mem_toFinset,inventoryWords_exact,spelledInventory_mem]

theorem rawPool_each (K : List (Word A)) {v : Word A} (hv : v∈(rawPool K).value) :
    v.length≤mass K := by
  rw [rawPool,flatMap_value,List.mem_flatMap] at hv
  obtain ⟨w,hw,hv⟩ := hv
  rw [inventoryWords_exact,spelledInventory_mem] at hv
  exact (inventory_length_le w hv).trans (member_length_le_mass hw)

def poolPieces (b : ℕ) := (b+1)^2
def poolEmit (b : ℕ) := 2+poolPieces b*(2*b+6)

omit [DecidableEq A] in
theorem rawPool_bounds (K : List (Word A)) :
    (rawPool K).steps≤1+mass K*(poolEmit (mass K)+poolPieces (mass K)+1) ∧
      (rawPool K).value.length≤mass K*poolPieces (mass K) := by
  let b := mass K
  obtain ⟨hs,hl⟩ := flatMap_bounds (fun w : Word A => inventoryWords w) K (poolEmit b) (poolPieces b) (by
    intro w h
    have hL := member_length_le_mass h
    have hD : (w.length+1)^2≤poolPieces b := Nat.pow_le_pow_left (Nat.add_le_add_right hL 1) _
    constructor
    · exact (inventoryWords_steps w).trans (Nat.add_le_add_left (Nat.mul_le_mul hD
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL) 6)) 2)
    · rw [inventoryWords_exact,spelledInventory_len]
      exact hD)
  exact ⟨hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mass_length K)) 1),
    hl.trans (Nat.mul_le_mul_right _ (mass_length K))⟩

def wordCmp (x y : Word A) : Work Bool := eqWord x.toList y.toList

theorem wordCmp_exact (x y : Word A) : (wordCmp x y).value=true ↔ x=y :=
  (eqWord_spec _ _).trans FreeMonoid.toList.injective.eq_iff

def observedPool (K : List (Word A)) : Work (List (Word A)) :=
  (rawPool K).thenDo (P13.MeteredDedup.dedup wordCmp)

theorem observedPool_exact (K : List (Word A)) (w : Word A) :
    w∈(observedPool K).value ↔ w∈pool K.toFinset := by
  rw [observedPool,Work.thenDo,P13.MeteredDedup.mem_same _ wordCmp_exact]
  exact rawPool_exact K w

theorem observedPool_nodup (K : List (Word A)) : (observedPool K).value.Nodup :=
  P13.MeteredDedup.nodup _ wordCmp_exact _

def poolBudget (b : ℕ) := 2+b*(poolEmit b+poolPieces b+1)+
  P13.MeteredDedup.debit (b*poolPieces b) (b+1)

theorem observedPool_steps (K : List (Word A)) :
    (observedPool K).steps≤poolBudget (mass K) := by
  let x := rawPool K
  let b := mass K
  let d := P13.MeteredDedup.dedup wordCmp x.value
  obtain ⟨hs,hl⟩ := rawPool_bounds K
  have hD := P13.MeteredDedup.work_le wordCmp wordCmp_exact x.value (b+1)
    (fun a ha a' _ => (eqWord_steps a.toList a'.toList).trans
      (Nat.add_le_add_right (rawPool_each K ha) 1))
  have hM : P13.MeteredDedup.debit x.value.length (b+1)≤
      P13.MeteredDedup.debit (b*poolPieces b) (b+1) := by
    unfold P13.MeteredDedup.debit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)) 1
  change x.steps+d.steps+1≤_
  have hi := hD.trans hM
  unfold poolBudget
  change _≤2+b*(poolEmit b+poolPieces b+1)+P13.MeteredDedup.debit (b*poolPieces b) (b+1)
  change x.steps≤1+b*(poolEmit b+poolPieces b+1) at hs
  change d.steps≤_ at hi
  omega

end P13.MCFG.TupleLearning.Candidates
