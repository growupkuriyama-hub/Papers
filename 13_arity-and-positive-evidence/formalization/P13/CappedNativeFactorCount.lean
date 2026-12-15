import P13.TemplateLiteralBlocks
import P13.CappedDisplayBound

/-! Connect the bounded display token calculation to an actual
linear nondeleting native rule: the sum of its slot occurrences is exactly
the sum of its children's fan-outs. -/
namespace P13.MCFG.CappedNativeFactorCount

open P13.CappedDisplayBound
variable {A : Type} {d r : ℕ} {ar : Fin r → ℕ}

def token : Symbol A ar → Token A (Var ar)
  | .inl a => .letter a
  | .inr v => .slot v

theorem slots_eq (row : List (Symbol A ar)) :
    slots (row.map token) = (readVars row).length := by
  induction row with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [token,slots,readVars,ih,Nat.add_comm]

def parts (q : Rule A d ar) (context : Fin d → List A) :=
  List.ofFn fun j => (context j, (q.body j).map token)

theorem slot_total (q : Rule A d ar) (context : Fin d → List A) :
    totalSlots (parts q context) = ∑ j : Fin r, ar j := by
  have h := LiteralBlocks.entire_block_count q
  simp only [LiteralBlocks.block_count,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  simp only [totalSlots,parts,List.map_ofFn,Function.comp_apply,slots_eq,List.sum_ofFn]
  omega

theorem count_bound (q : Rule A d ar) (context : Fin d → List A) (f c : ℕ)
    (hd : d ≤ f) (hr : r ≤ c) (hc : ∀ j, ar j ≤ f) :
    (parts q context).length ≤ f ∧ totalSlots (parts q context) ≤ f*c := by
  refine ⟨by simpa [parts] using hd,?_⟩
  rw [slot_total]
  calc
    _ ≤ ∑ _ : Fin r, f := Finset.sum_le_sum (fun j _ => hc j)
    _ = f*r := by simp [Nat.mul_comm]
    _ ≤ f*c := Nat.mul_le_mul_left _ hr

theorem native_capped_display (B : List A → Prop) (q : Rule A d ar)
    (context : Fin d → List A) (name : Var ar → List A) (last : List A) (f c : ℕ)
    (hd : d ≤ f) (hr : r ≤ c) (hc : ∀ j, ar j ≤ f)
    (hs : ∀ j, solitary ((q.body j).map token))
    (hC : ∀ j, B (context j) ∨ context j = [])
    (hLast : B last ∨ last = []) (hName : ∀ i, B (name i) ∨ name i = []) :
    P13.CappedProductDomain.AtMost (fun w => B w ∨ ∃ a, w = [a])
      (2*f*c+2*f+1) (displayed name (parts q context) last) := by
  obtain ⟨hp,hn⟩ := count_bound q context f c hd hr hc
  refine capped_display B name (parts q context) last f c hp hn ?_ ?_ hLast hName
  · intro p h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact hs j
  · intro p h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact hC j

private theorem flat_render_eq (x : (i : Fin r) → Tuple A (ar i))
    (xs : List (Symbol A ar)) :
    ((xs.map token).map (render (fun v => (x v.1 v.2).val.toList))).flatten =
      (spell x xs).toList := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_map] at ih
    cases z <;> simp [token,render,Symbol.render,List.flatten_cons,ih,FreeMonoid.toList_mul]

theorem native_spelling (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i))
    (context : Fin d → List A) (last : List A) :
    displayed (fun v => (x v.1 v.2).val.toList) (parts q context) last =
      (List.ofFn fun i => context i ++ (q.eval x i).val.toList).flatten ++ last := by
  let xs := List.ofFn (fun i => (context i,q.body i))
  have hgen (P : List (List A × List (Symbol A ar))) :
      (body (fun v => (x v.1 v.2).val.toList)
        (P.map (fun a => (a.1,a.2.map token)))).flatten =
      (P.map (fun a => a.1 ++ (spell x a.2).toList)).flatten := by
    induction P with
    | nil => rfl
    | cons a P ih =>
      simp only [body,List.map_cons,List.flatMap_cons,List.flatten_append,List.flatten_cons] at ih ⊢
      rw [ih,flat_render_eq]
  have hh := hgen xs
  simp only [xs,List.map_ofFn,Function.comp_apply] at hh
  simpa [displayed,parts,Rule.eval] using congrArg (· ++ last) hh

end P13.MCFG.CappedNativeFactorCount
