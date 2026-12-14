import P13.DiagnosticSupport.WordWork
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange

/-! A concrete Cartesian-product enumeration with dependent slots.
The recursive tail list is formed once. The debit counts outer-loop
inspections, tuple construction and list cells, not the cost of
later comparing the entries. -/
namespace P13.MeteredDependent
open P11.WordWork
open scoped BigOperators

def tupleList : {n : ℕ} → {F : Fin n→Type u} →
    (∀ i,List (F i)) → Work (List (∀ i,F i))
  | 0, _F, _ => ⟨[fun i => Fin.elim0 i],1⟩
  | n+1,F,row =>
    let tail := tupleList (n:=n) (F:=fun i => F i.succ) (fun i => row i.succ)
    let head := row 0
    ⟨head.flatMap (fun a => tail.value.map (fun f => Fin.cases a f)),
      1+tail.steps+2*(head.length+1)*(tail.value.length+1)⟩

theorem tupleList_mem {n : ℕ} {F : Fin n→Type u} (row : ∀ i,List (F i)) (x : ∀ i,F i) :
    x∈(tupleList row).value ↔ ∀ i,x i∈row i := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    constructor
    · intro h i
      have hm : ∃ a ∈ row 0,∃ f ∈ (tupleList (fun i => row i.succ)).value, Fin.cases a f=x := by
        obtain ⟨a,ha,hM⟩ := List.mem_flatMap.mp h
        obtain ⟨f,hf,he⟩ := List.mem_map.mp hM
        exact ⟨a,ha,f,hf,he⟩
      obtain ⟨a,ha,f,hf,rfl⟩ := hm
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact (ih _ f).mp hf j
    · intro h
      have hT := (ih (fun i => row i.succ) (fun i => x i.succ)).mpr (fun i => h i.succ)
      exact List.mem_flatMap.mpr ⟨x 0,h 0,List.mem_map.mpr
        ⟨(fun i => x i.succ),hT,funext (Fin.cases rfl (fun _ => rfl))⟩⟩

theorem flatMap_const_len {A B : Type*} (xs : List A) (f : A→List B) (k : ℕ)
    (h : ∀ x∈xs,(f x).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),Nat.add_comm]

theorem tupleList_length {n : ℕ} {F : Fin n→Type u} (row : ∀ i,List (F i)) :
    (tupleList row).value.length=∏ i,(row i).length := by
  induction n with
  | zero => simp [tupleList]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change ((row 0).flatMap (fun a => (tupleList (fun i => row i.succ)).value.map
      (fun z => (Fin.cases a z : ∀ i : Fin (n+1),F i)))).length=(row 0).length*_
    rw [flatMap_const_len _ _ (tupleList (fun i => row i.succ)).value.length
      (fun _ _ => List.length_map _),ih]

theorem tupleList_len_le {n : ℕ} {F : Fin n→Type u} (row : ∀ i,List (F i))
    (B : ℕ) (hB : ∀ i,(row i).length≤B) : (tupleList row).value.length≤B^n := by
  rw [tupleList_length]
  exact (Finset.prod_le_prod' (fun i _ => hB i)).trans_eq (by simp)

def debit (B n : ℕ) : ℕ := (n+1)*(1+2*(B+2)^(n+1))

theorem tupleList_steps {n : ℕ} {F : Fin n→Type u} (row : ∀ i,List (F i))
    (B : ℕ) (hB : ∀ i,(row i).length≤B) : (tupleList row).steps≤debit B n := by
  induction n with
  | zero => simp [tupleList,debit]
  | succ n ih =>
    let tail := tupleList (n:=n) (F:=fun i => F i.succ) (fun i => row i.succ)
    have hc : tail.steps≤debit B n := ih _ (fun i => hB i.succ)
    have hl : tail.value.length≤B^n := tupleList_len_le _ B (fun i => hB i.succ)
    have hb : B^n+1≤(B+2)^(n+1) := by
      have hP : B^n≤(B+2)^n := Nat.pow_le_pow_left (by omega) _
      have hz : 1≤(B+2)^n := Nat.pow_pos (by omega)
      calc
        _ ≤ (B+2)^n+(B+2)^n := Nat.add_le_add hP hz
        _ = (B+2)^n*2 := (Nat.mul_two _).symm
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hh : 2*((row 0).length+1)*(tail.value.length+1)≤2*(B+2)^(n+2) := by
      calc
        _ ≤ 2*(B+2)*(B+2)^(n+1) := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by have := hB 0; omega)) ((Nat.add_le_add_right hl _).trans hb)
        _ = _ := by rw [pow_succ (B+2) (n+1)]; ac_rfl
    have hD : 1+(debit B n)+2*(B+2)^(n+2)≤debit B (n+1) := by
      unfold debit
      have hp : (B+2)^(n+1)≤(B+2)^(n+2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      calc
        _ = (n+1)*(1+2*(B+2)^(n+1))+(1+2*(B+2)^(n+2)) := by ac_rfl
        _ ≤ (n+1)*(1+2*(B+2)^(n+2))+(1+2*(B+2)^(n+2)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp) 1)) _
        _ = _ := by
          change _=((n+1)+1)*(1+2*(B+2)^(n+2))
          rw [Nat.add_mul (n+1) 1,Nat.one_mul]
    change 1+tail.steps+2*((row 0).length+1)*(tail.value.length+1)≤_
    exact (Nat.add_le_add (Nat.add_le_add_left hc _) hh).trans hD

end P13.MeteredDependent
