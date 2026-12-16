import P13.CappedNativeFactorCount
import P13.CompletionWeight

/-! The cap-domain membership for a genuine tuple-context filling, not
just a list of displayed pieces. Exactly d-1 gaps may add a factor. -/
namespace P13.MCFG.CappedNativeFactorCount
open P11.FixedTyping P13.CappedDisplayBound
variable {A : Type} {d r : ℕ} {ar : Fin r → ℕ}

def placed (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i)) (E : TupleContext A d)
    (j : Fin d) : List (List A) :=
  ((q.body j).map token).map (render (fun v => (x v.1 v.2).val.toList)) ++
    if h : j.val < d-1 then [(E.gaps ⟨j.val,h⟩).val.toList] else []

private theorem row_eval_list (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i)) (j : Fin d) :
    (((q.body j).map token).map (render (fun v => (x v.1 v.2).val.toList))).flatten =
     (q.eval x j).val.toList := by
  change _ = (spell x (q.body j)).toList
  generalize q.body j = xs
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_map] at ih
    cases z <;> simp [token,render,Symbol.render,List.flatten_cons,ih,FreeMonoid.toList_mul]

theorem placed_exact (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i))
    (E : TupleContext A d) :
    (E.left.toList :: (List.ofFn (placed q x E)).flatten ++ [E.right.toList]).flatten =
      (E.fill (q.eval x)).toList := by
  have h₁ (j : Fin d) : (placed q x E j).flatten =
      (((q.eval x j).val * (if h : j.val < d-1 then (E.gaps ⟨j.val,h⟩).val else 1))).toList := by
    rw [placed,List.flatten_append,row_eval_list,FreeMonoid.toList_mul]
    split <;> simp_all
  have flatten_prod (ys : List (Word A)) :
      (ys.map FreeMonoid.toList).flatten = ys.prod.toList := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.flatten_cons,List.prod_cons,FreeMonoid.toList_mul,ih]
  simp only [List.flatten_cons,List.flatten_append,TupleContext.fill,FreeMonoid.toList_mul,
    ←flatten_prod,List.map_ofFn,Function.comp_def,List.flatten_cons,List.flatten_nil,List.append_nil]
  have hMap : (fun i => (placed q x E i).flatten) = fun j =>
      (((q.eval x j).val * (if h : j.val < d-1 then (E.gaps ⟨j.val,h⟩).val else 1))).toList :=
    funext h₁
  rw [List.flatten_flatten,List.map_ofFn,Function.comp_def,hMap,List.append_assoc]
  simp only [FreeMonoid.toList_mul,List.append_assoc]

private theorem gap_count (d : ℕ) :
    (∑ j : Fin d, if j.val < d-1 then (1 : ℕ) else 0) = d-1 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Fin.sum_univ_castSucc]
    simp [Fin.is_lt,Fin.val_last]

theorem context_fill_capped (B : List A → Prop) (q : Rule A d ar)
    (x : (i : Fin r) → Tuple A (ar i)) (E : TupleContext A d) (f c : ℕ)
    (hd0 : 0 < d) (hd : d ≤ f) (hr : r ≤ c) (hc : ∀ i, ar i ≤ f)
    (hs : ∀ i, solitary ((q.body i).map token))
    (hx : ∀ i j, B (x i j).val.toList)
    (hC : B E.left.toList ∧ B E.right.toList ∧ ∀ j, B (E.gaps j).val.toList) :
    P13.CappedProductDomain.AtMost (fun w => B w ∨ ∃ a, w = [a])
      (2*f*c+2*f+1) (E.fill (q.eval x)).toList := by
  let ps := E.left.toList :: (List.ofFn (placed q x E)).flatten ++ [E.right.toList]
  refine ⟨ps,?_,?_,placed_exact q x E⟩
  · have hn := (count_bound q (fun _ => []) f c hd hr hc).2
    have ht := slot_total q (fun _ => [])
    have hslot (i : Fin d) := component_bound ((q.body i).map token) (hs i)
    have hsum : (∑ j : Fin d, slots ((q.body j).map token)) ≤ f*c := by
      simpa [totalSlots,parts,List.map_ofFn,Function.comp_def,List.sum_ofFn] using hn
    have hrow (i : Fin d) : (placed q x E i).length ≤
        2*slots ((q.body i).map token) + 1 + (if i.val < d-1 then 1 else 0) := by
      have hlen := hslot i
      simp only [placed,List.length_append,List.length_map] at hlen ⊢
      split <;> simp_all
    have hsumrow := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hrow i
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,gap_count] at hsumrow
    simp only [ps,List.length_cons,List.length_append,List.length_flatten,List.map_ofFn,Function.comp_def,
      List.sum_ofFn,List.length_nil,Nat.mul_assoc]
    omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl hC.1
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨p,hp,hw⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      simp only [placed,List.mem_append] at hw
      rcases hw with h | h
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        cases u with
        | letter a => exact .inr ⟨a,rfl⟩
        | slot v => exact .inl (hx v.1 v.2)
      · split at h
        · rename_i hv
          have he := List.mem_singleton.mp h
          exact .inl (he.symm ▸ hC.2.2 ⟨j.val,hv⟩)
        · simp at h
    · have he := List.mem_singleton.mp h
      exact .inl (he.symm ▸ hC.2.1)

end P13.MCFG.CappedNativeFactorCount
