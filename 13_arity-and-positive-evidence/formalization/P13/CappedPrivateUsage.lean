import Std

/-! Private adapters in the fixed-cap construction are not shared between
old rules. Each use of an old rule emits its core and its private unary
adapters once. This module is the counting model for that correspondence. -/
namespace P13.CappedPrivateUsage

variable {R : Type} [DecidableEq R]

def emitted (added : R → Nat) (r : R) : List (R × Nat) :=
  (List.range (added r + 1)).map (Prod.mk r)

def expanded (added : R → Nat) (trace : List R) : List (R × Nat) :=
  trace.flatMap (emitted added)

private theorem count_nodup {S : Type} [DecidableEq S] [BEq S] [LawfulBEq S] (xs : List S)
    (h : xs.Nodup) (a : S) : xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases he : b = a
    · subst b
      simp [List.count_cons,ih ht,hn]
    · simp [List.count_cons,ih ht,he,Ne.symm he]

theorem emitted_count (added : R → Nat) (r q : R) (j : Nat) :
    (emitted added r).count (q,j) =
      if r = q ∧ j ≤ added r then 1 else 0 := by
  have hn : (emitted added r).Nodup :=
    List.nodup_range.map (fun k => (r,k)) (fun a b hab he => hab (congrArg Prod.snd he))
  rw [count_nodup _ hn]
  have hm : (q,j) ∈ emitted added r ↔ r = q ∧ j ≤ added r := by
    rw [emitted,List.mem_map]
    constructor
    · rintro ⟨k,hk,he⟩
      obtain ⟨e,rfl⟩ := Prod.mk.inj he
      exact ⟨e, Nat.le_of_lt_succ (List.mem_range.mp hk)⟩
    · rintro ⟨rfl,hj⟩
      exact ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩
  by_cases h : r = q ∧ j ≤ added r
  · rw [if_pos h, if_pos (hm.mpr h)]
  · simp [h, show (q,j) ∉ emitted added r from fun e => h (hm.mp e)]

theorem expanded_count (added : R → Nat) (trace : List R) (q : R) (j : Nat) :
    (expanded added trace).count (q,j) = if j ≤ added q then trace.count q else 0 := by
  induction trace with
  | nil => simp [expanded]
  | cons r trace ih =>
    simp only [expanded,List.flatMap_cons,List.count_append,emitted_count,List.count_cons] at *
    by_cases e : r = q
    · subst r
      by_cases h : j ≤ added q <;> simp [h, ih, Nat.add_comm]
    · by_cases h : j ≤ added q <;> simp [e,h,ih]

/-- Rank zero needs only rank one in the adapter construction. This is
the numerical bound for the core rules of rank at most r and adapters
of rank at most one, independent of their number. -/
theorem transformed_rank {rank r c : Nat} (hr : r ≤ c) (hc : 1 ≤ c)
    (h : rank ≤ r ∨ rank ≤ 1) : rank ≤ max 1 r ∧ max 1 r ≤ c := by
  omega

theorem private_thickness (added : R → Nat) (trace : List R) (T : Nat)
    (hT : ∀ q, trace.count q ≤ T) (p : R × Nat) :
    (expanded added trace).count p ≤ T := by
  obtain ⟨q,j⟩ := p
  rw [expanded_count]
  split
  · exact hT q
  · omega

end P13.CappedPrivateUsage
