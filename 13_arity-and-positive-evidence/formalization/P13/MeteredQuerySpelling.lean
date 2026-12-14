import P13.MeteredNativeQuery
import Mathlib.Data.List.FinRange

/-! Actual word-bearing candidate tests for a native query.
Spelling a row and comparing each produced component with the
substring inventory are charged at list-cell and letter granularity. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.MCFG.FanOne P13.MCFG.Substring P13.Lower P11.WordWork
variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
local instance : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [DecidableEq A] in
theorem slice_length_le (w : Word A) (p : Fin (w.length+1)×Fin (w.length+1)) :
    (slice w p).length≤w.length := by
  change ((w.toList.drop p.1.val).take p.2.val).length≤w.toList.length
  exact (List.length_take_le' ..).trans (by rw [List.length_drop]; exact Nat.sub_le ..)

theorem inventory_length_le (w : Word A) {u : Word A} (h : u∈Substring.words w) : u.length≤w.length := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
  exact slice_length_le w p

def spellWork {r : ℕ} {fan : Fin r→ℕ} (a : (j : Fin r)→Tuple A (fan j)) :
    List (Symbol A fan) → Work (List A)
  | [] => ⟨[],1⟩
  | x::xs =>
    let p := (Symbol.render a x).toList
    let t := spellWork a xs
    ⟨p++t.value,p.length+t.steps+2⟩

omit [DecidableEq A] in
theorem spellWork_exact {r : ℕ} {fan : Fin r→ℕ} (a : (j : Fin r)→Tuple A (fan j))
    (xs : List (Symbol A fan)) : (spellWork a xs).value=(spell a xs).toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [spellWork,spell_cons,FreeMonoid.toList_mul,ih]

theorem spellWork_steps {r : ℕ} {fan : Fin r→ℕ} (w : Word A)
    (a : (j : Fin r)→Saved w (fan j)) (xs : List (Symbol A fan)) :
    (spellWork (fun j => value w (a j)) xs).steps≤1+xs.length*(w.length+3) := by
  induction xs with
  | nil => simp [spellWork]
  | cons x xs ih =>
    have hX : (Symbol.render (fun j => value w (a j)) x).length≤w.length+1 := by
      cases x with
      | inl _ => exact Nat.succ_le_succ (Nat.zero_le _)
      | inr v => exact (inventory_length_le w ((a v.1 v.2).val.property)).trans (Nat.le_succ _)
    change (Symbol.render (fun j => value w (a j)) x).length+
      (spellWork (fun j => value w (a j)) xs).steps+2≤1+(xs.length+1)*(w.length+3)
    rw [Nat.add_mul,Nat.one_mul]
    omega

variable (G : CountedMCFG A N) (w : Word A)

def perRow (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) (i : Fin (G.grammar.fan r.1)) : Work Bool :=
  (spellWork (fun j => value w (xs j)) (r.2.template.body i)).thenDo
    (fun produced => any (fun v : Word A => eqWord v.toList produced) inventory)

-- A word of the inventory is compared letter by letter to the produced row.
omit [DecidableEq N] [Fintype N] in
theorem perRow_exact (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) (i : Fin (G.grammar.fan r.1)) :
    (perRow G w r xs inventory i).value=true ↔ (produced G w r xs i).val ∈ inventory := by
  simp only [perRow,Work.thenDo,any_spec,eqWord_spec,spellWork_exact]
  constructor
  · rintro ⟨u,hu,he⟩
    have hh : u=(produced G w r xs i).val := FreeMonoid.toList.injective he
    exact hh ▸ hu
  · intro h
    exact ⟨_,h,rfl⟩

omit [DecidableEq N] [Fintype N] in
theorem perRow_budget (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) (hI : ∀ u∈inventory,u.length≤w.length)
    (i : Fin (G.grammar.fan r.1)) :
    (perRow G w r xs inventory i).steps≤3+(r.2.template.body i).length*(w.length+3)+
      inventory.length*(w.length+2) := by
  have hS := spellWork_steps w xs (r.2.template.body i)
  let u := (spellWork (fun j => value w (xs j)) (r.2.template.body i)).value
  have hI' := any_steps (fun v : Word A => eqWord v.toList u) inventory (w.length+1)
    (fun v hv => (eqWord_steps v.toList u).trans (Nat.add_le_add_right (hI v hv) 1))
  change _≤1+inventory.length*(w.length+2) at hI'
  change (spellWork (fun j => value w (xs j)) (r.2.template.body i)).steps+
    (any (fun v : Word A => eqWord v.toList u) inventory).steps+1≤_
  omega

def candidateCheck (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) : Work Bool :=
  all (perRow G w r xs inventory) (List.finRange (G.grammar.fan r.1))

omit [DecidableEq N] [Fintype N] in
theorem candidateCheck_exact (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) (hI : ∀ u, u∈inventory ↔ u∈Substring.words w) :
    (candidateCheck G w r xs inventory).value=true ↔ CanStore G w r xs := by
  simp only [candidateCheck,all_spec,List.mem_finRange,forall_true_left,perRow_exact,hI,CanStore]

omit [DecidableEq N] [Fintype N] in
theorem candidateCheck_budget (r : RuleId G.grammar) (xs : Choice G w r)
    (inventory : List (Word A)) (hI : ∀ u∈inventory,u.length≤w.length) :
    (candidateCheck G w r xs inventory).steps≤1+(G.grammar.fan r.1)*
      (4+(List.ofFn r.2.template.body).flatten.length*(w.length+3)+inventory.length*(w.length+2)) := by
  let K := 3+(List.ofFn r.2.template.body).flatten.length*(w.length+3)+inventory.length*(w.length+2)
  have hB (i : Fin (G.grammar.fan r.1)) : (r.2.template.body i).length≤
      (List.ofFn r.2.template.body).flatten.length :=
    by
      obtain ⟨u,v,he⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ :
        r.2.template.body i ∈ List.ofFn r.2.template.body)
      rw [he,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
      omega
  have hC (i : Fin (G.grammar.fan r.1)) : (perRow G w r xs inventory i).steps≤K :=
    (perRow_budget G w r xs inventory hI i).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hB i)) _) _)
  have hA := all_steps (perRow G w r xs inventory) (List.finRange (G.grammar.fan r.1)) K (fun i _ => hC i)
  rw [List.length_finRange] at hA
  have he : K+1=4+(List.ofFn r.2.template.body).flatten.length*(w.length+3)+inventory.length*(w.length+2) := by
    unfold K
    omega
  rw [he] at hA
  exact hA

end P13.MCFG.QueryChart
