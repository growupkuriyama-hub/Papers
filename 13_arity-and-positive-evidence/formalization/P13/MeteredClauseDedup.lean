import P13.MeteredQueryEquality

/-! Stable duplicate elimination with explicit comparison charges.
The normalization preserves exactly the finite-set table. -/
namespace P13.MeteredDedup
open P11.WordWork
variable {T : Type*}

def dedup (cmp : T→T→Work Bool) : List T→Work (List T)
  | [] => Work.ret []
  | x::xs =>
    let tail := dedup cmp xs
    let h := mem cmp x tail.value
    ⟨if h.value then tail.value else x::tail.value,tail.steps+h.steps+1⟩

theorem mem_same (cmp : T→T→Work Bool) (h : ∀ x y,(cmp x y).value=true ↔ x=y)
    (xs : List T) (x : T) : x∈(dedup cmp xs).value ↔ x∈xs := by
  induction xs generalizing x with
  | nil => simp [dedup,Work.ret]
  | cons y ys ih =>
    by_cases hy : (mem cmp y (dedup cmp ys).value).value=true
    · have hm := (mem_spec cmp h y _).mp hy
      have hY := (ih y).mp hm
      simp only [dedup,hy,if_true,ih,List.mem_cons]
      exact ⟨.inr,fun hg => hg.elim (fun he => he.symm ▸ hY) id⟩
    · simp only [dedup,hy,Bool.false_eq_true,if_false,List.mem_cons,ih]

theorem nodup (cmp : T→T→Work Bool) (h : ∀ x y,(cmp x y).value=true ↔ x=y)
    (xs : List T) : (dedup cmp xs).value.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases hm : (mem cmp x (dedup cmp xs).value).value=true
    · simpa only [dedup,hm,if_true] using ih
    · simp only [dedup,hm,Bool.false_eq_true,if_false,List.nodup_cons]
      exact ⟨fun hc => hm ((mem_spec cmp h x _).mpr hc),ih⟩

theorem length_le (cmp : T→T→Work Bool) (xs : List T) :
    (dedup cmp xs).value.length≤xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (mem cmp x (dedup cmp xs).value).value=true
    · simp only [dedup,h,if_true,List.length_cons]
      exact ih.trans (Nat.le_succ _)
    · simp only [dedup,h,Bool.false_eq_true,if_false,List.length_cons]
      exact Nat.succ_le_succ ih

def debit (n c : ℕ) := 1+n*n*(c+3)

theorem work_le (cmp : T→T→Work Bool) (he : ∀ x y,(cmp x y).value=true ↔ x=y)
    (xs : List T) (c : ℕ) (h : ∀ x∈xs,∀ y∈xs,(cmp x y).steps≤c) :
    (dedup cmp xs).steps≤debit xs.length c := by
  induction xs with
  | nil => simp [dedup,debit,Work.ret]
  | cons x xs ih =>
    have hT := ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    let ys := (dedup cmp xs).value
    have hh (y : T) (hy : y∈ys) : (cmp x y).steps≤c :=
      h x List.mem_cons_self y (List.mem_cons_of_mem _ ((mem_same cmp he xs y).mp hy))
    have hM := any_steps (cmp x) ys c hh
    change (dedup cmp xs).steps+(any (cmp x) ys).steps+1≤debit (xs.length+1) c
    have hY : ys.length≤xs.length := length_le cmp xs
    have hC := Nat.mul_le_mul_right (c+1) hY
    have hB : (1+xs.length*xs.length*(c+3))+(1+xs.length*(c+1))+1≤
        1+(xs.length+1)*(xs.length+1)*(c+3) := by
      have hh := Nat.mul_le_mul_left xs.length (show c+1≤2*(c+3) by omega)
      have hMid : xs.length*(2*(c+3)) = 2*xs.length*(c+3) := by ac_rfl
      rw [hMid] at hh
      have hEq : (xs.length+1)*(xs.length+1)*(c+3) =
          xs.length*xs.length*(c+3)+2*xs.length*(c+3)+(c+3) := by ring
      rw [hEq]
      omega
    exact (Nat.add_le_add_right (Nat.add_le_add hT (hM.trans (Nat.add_le_add_left hC _))) _).trans hB

end P13.MeteredDedup
