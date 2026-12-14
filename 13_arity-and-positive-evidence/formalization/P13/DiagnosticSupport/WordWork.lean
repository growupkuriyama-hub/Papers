import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! A reference work model for the word learner. We count elementary
list steps, comparisons of letters and boundary indices, and finite
observer operations. There is no unit-cost comparison of whole words. -/
namespace P11.WordWork

structure Work (α : Type*) where
  value : α
  steps : ℕ

def Work.thenDo {α β : Type*} (p : Work α) (f : α → Work β) : Work β :=
  let q := f p.value
  ⟨q.value,p.steps+q.steps+1⟩

def Work.ret {α : Type*} (x : α) : Work α := ⟨x,1⟩

variable {α β : Type*}

def both (p q : Work Bool) : Work Bool :=
  ⟨p.value && q.value,p.steps+q.steps+1⟩

def either (p q : Work Bool) : Work Bool :=
  ⟨p.value || q.value,p.steps+q.steps+1⟩

def eqAtom [DecidableEq α] (x y : α) : Work Bool := ⟨decide (x=y),1⟩

def eqWord [DecidableEq α] : List α → List α → Work Bool
  | [], [] => ⟨true,1⟩
  | a::x,b::y =>
    if a=b then
      let p := eqWord x y
      ⟨p.value,p.steps+1⟩
    else ⟨false,1⟩
  | _, _ => ⟨false,1⟩

theorem eqWord_spec [DecidableEq α] (x y : List α) :
    (eqWord x y).value=true ↔ x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp [eqWord]
  | cons a x ih =>
    cases y with
    | nil => simp [eqWord]
    | cons b y =>
      by_cases h : a=b <;> simp [eqWord,h,ih]

theorem eqWord_steps [DecidableEq α] (x y : List α) :
    (eqWord x y).steps≤x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [eqWord]
  | cons a x ih =>
    cases y with
    | nil => simp [eqWord]
    | cons b y =>
      by_cases h : a=b
      · simpa [eqWord,h] using Nat.add_le_add_right (ih y) 1
      · simp [eqWord,h]

def all (p : α → Work Bool) : List α → Work Bool
  | [] => ⟨true,1⟩
  | x::xs => both (p x) (all p xs)

def any (p : α → Work Bool) : List α → Work Bool
  | [] => ⟨false,1⟩
  | x::xs => either (p x) (any p xs)

theorem all_spec (p : α → Work Bool) (xs : List α) :
    (all p xs).value=true ↔ ∀ x ∈ xs, (p x).value=true := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih => simp only [all,both,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem any_spec (p : α → Work Bool) (xs : List α) :
    (any p xs).value=true ↔ ∃ x ∈ xs, (p x).value=true := by
  induction xs with
  | nil => simp [any]
  | cons x xs ih =>
    rw [any,either,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨y,hy,hh⟩)
      · exact ⟨x,List.mem_cons_self ..,h⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,hh⟩
    · rintro ⟨y,hy,hh⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hh
      · exact Or.inr ⟨y,hy,hh⟩

theorem all_steps (p : α → Work Bool) (xs : List α) (k : ℕ)
    (hp : ∀ x ∈ xs, (p x).steps≤k) :
    (all p xs).steps≤1+xs.length*(k+1) := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    have h₁ := hp x (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp only [all,both,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem any_steps (p : α → Work Bool) (xs : List α) (k : ℕ)
    (hp : ∀ x ∈ xs, (p x).steps≤k) :
    (any p xs).steps≤1+xs.length*(k+1) := by
  induction xs with
  | nil => simp [any]
  | cons x xs ih =>
    have h₁ := hp x (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp only [any,either,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def mem (eq : α → α → Work Bool) (x : α) (xs : List α) : Work Bool :=
  any (eq x) xs

theorem mem_spec (eq : α → α → Work Bool)
    (h : ∀ x y, (eq x y).value=true ↔ x=y) (x : α) (xs : List α) :
    (mem eq x xs).value=true ↔ x ∈ xs := by
  rw [mem,any_spec]
  simp [h,eq_comm]

def filter (p : α → Work Bool) : List α → Work (List α)
  | [] => ⟨[],1⟩
  | x::xs =>
    let hit := p x
    let tail := filter p xs
    ⟨if hit.value then x::tail.value else tail.value,hit.steps+tail.steps+1⟩

theorem filter_value (p : α → Work Bool) (xs : List α) :
    (filter p xs).value=xs.filter (fun x => (p x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (p x).value <;> simp [filter,ih,h]

theorem filter_steps (p : α → Work Bool) (xs : List α) (k : ℕ)
    (hp : ∀ x ∈ xs, (p x).steps≤k) :
    (filter p xs).steps≤1+xs.length*(k+1) := by
  induction xs with
  | nil => simp [filter]
  | cons x xs ih =>
    have h₁ := hp x (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp only [filter,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def map (f : α → Work β) : List α → Work (List β)
  | [] => ⟨[],1⟩
  | x::xs =>
    let y := f x
    let tail := map f xs
    ⟨y.value::tail.value,y.steps+tail.steps+1⟩

theorem map_value (f : α → Work β) (xs : List α) :
    (map f xs).value=xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [map,ih]

theorem map_steps (f : α → Work β) (xs : List α) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).steps≤k) :
    (map f xs).steps≤1+xs.length*(k+1) := by
  induction xs with
  | nil => simp [map]
  | cons x xs ih =>
    have h₁ := hf x (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simp only [map,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def flatMap (f : α → Work (List β)) : List α → Work (List β)
  | [] => ⟨[],1⟩
  | x::xs =>
    let front := f x
    let tail := flatMap f xs
    ⟨front.value++tail.value,front.steps+front.value.length+tail.steps+1⟩

theorem flatMap_value (f : α → Work (List β)) (xs : List α) :
    (flatMap f xs).value=xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatMap,ih]

theorem flatMap_bounds (f : α → Work (List β)) (xs : List α) (k n : ℕ)
    (hf : ∀ x ∈ xs, (f x).steps≤k ∧ (f x).value.length≤n) :
    (flatMap f xs).steps≤1+xs.length*(k+n+1) ∧
      (flatMap f xs).value.length≤xs.length*n := by
  induction xs with
  | nil => simp [flatMap]
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := hf x (List.mem_cons_self ..)
    obtain ⟨h₃,h₄⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simp only [flatMap,List.length_cons,List.length_append,Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,by omega⟩

end P11.WordWork
