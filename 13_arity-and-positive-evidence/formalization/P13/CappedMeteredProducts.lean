import P13.CappedProductDomain
import P13.DiagnosticSupport.WordWork
import Mathlib.Tactic.Ring

/-! Meter the actual bounded cap product enumeration. Immutable
concatenation copies only its left factor, and the row-list append
is charged separately by the list-cell work combinators. -/
namespace P13.CappedMeteredProducts

open P11.WordWork
open P13.CappedProductDomain
variable {A : Type}

def products (base : List (List A)) : ℕ → Work (List (List A))
  | 0 => ⟨[[]],2⟩
  | k+1 =>
    let p := products base k
    let out := P11.WordWork.flatMap
      (fun b => P11.WordWork.map (fun w => ⟨b ++ w,b.length+2⟩) p.value) ([]::base)
    ⟨out.value,p.steps+out.steps+2⟩

theorem products_exact (base : List (List A)) (k : ℕ) :
    (products base k).value = tuples base k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [products,flatMap_value,map_value,ih,tuples]

def productBudget (b l k : ℕ) : ℕ :=
  2+k*(3+(b+1)*(2+(b+1)^k*(l+4)))

theorem products_steps (base : List (List A)) (l k : ℕ)
    (hb : ∀ w ∈ base, w.length ≤ l) :
    (products base k).steps ≤ productBudget base.length l k := by
  induction k with
  | zero => simp [products,productBudget]
  | succ k ih =>
    let b := base.length+1
    let p := products base k
    let out := P11.WordWork.flatMap
      (fun v => P11.WordWork.map (fun w => (⟨v ++ w,v.length+2⟩ : Work (List A))) p.value)
      ([]::base)
    have hn : p.value.length = b^k := by rw [products_exact,tuples_length]
    have hEach (v : List A) (hv : v ∈ []::base) :
        (P11.WordWork.map (fun w => (⟨v++w,v.length+2⟩ : Work (List A))) p.value).steps ≤
          1+b^k*(l+3) ∧
        (P11.WordWork.map (fun w => (⟨v++w,v.length+2⟩ : Work (List A))) p.value).value.length ≤ b^k := by
      have hl : v.length ≤ l := (List.mem_cons.mp hv).elim (fun e => by simp [e]) (hb v)
      constructor
      · rw [←hn]
        exact map_steps _ _ _ (fun _ _ => by change v.length+2 ≤ l+2; omega)
      · simp [map_value,hn]
    have ho := (flatMap_bounds _ ([]::base) (1+b^k*(l+3)) (b^k) hEach).1
    change out.steps ≤ 1+b*(1+b^k*(l+3)+b^k+1) at ho
    have he : 1+b^k*(l+3)+b^k+1 = 2+b^k*(l+4) := by ring
    rw [he] at ho
    have hPow : b^k ≤ b^(k+1) := by
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have hm : 3+b*(2+b^k*(l+4)) ≤ 3+b*(2+b^(k+1)*(l+4)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hPow) _)) _
    have ht := Nat.mul_le_mul_left k hm
    change p.steps+out.steps+2 ≤ 2+(k+1)*(3+b*(2+b^(k+1)*(l+4)))
    rw [Nat.add_mul, Nat.one_mul]
    change p.steps ≤ 2+k*(3+b*(2+b^k*(l+4))) at ih
    omega

def shortProducts (base : List (List A)) (k l : ℕ) : Work (List (List A)) :=
  let p := products base k
  let keep := P11.WordWork.filter (fun w => ⟨decide (w.length ≤ l),w.length+2⟩) p.value
  ⟨keep.value,p.steps+keep.steps+1⟩

theorem shortProducts_exact (base : List (List A)) (k l : ℕ) :
    (shortProducts base k l).value = listAt base k l := by
  simp only [shortProducts,filter_value,products_exact,listAt]

theorem shortProducts_steps (base : List (List A)) (k l : ℕ)
    (hb : ∀ w ∈ base, w.length ≤ l) :
    (shortProducts base k l).steps ≤
      productBudget base.length l k+(base.length+1)^k*(k*l+3)+2 := by
  have h := products_steps base l k hb
  have hn : (products base k).value.length = (base.length+1)^k := by
    rw [products_exact,tuples_length]
  have hf := filter_steps (fun w : List A => ⟨decide (w.length ≤ l),w.length+2⟩)
      (products base k).value (k*l+2) (fun w hw => by
        rw [products_exact] at hw
        exact Nat.add_le_add_right (tuple_width base l k hb hw) 2)
  rw [hn] at hf
  rw [show k*l+2+1 = k*l+3 by omega] at hf
  change _ + _ + 1 ≤ _
  omega

end P13.CappedMeteredProducts
