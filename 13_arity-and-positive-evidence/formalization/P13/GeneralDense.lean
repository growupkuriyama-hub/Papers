import P13.GeneralHeight
import P13.GeneralExchange

/-! Lemma 5.3 for arbitrary MCFGs. Replacing subtrees one after another by
shortest yields, from left to right and from the root down, reaches every
length between the least one and the present one up to an error of the rule
thickness, with few edits. -/
namespace P13.General

open Finset

variable {A N : Type*} {G : Grammar A N}

theorem Ed_spell {κ b : ℕ × ℕ → ℕ} {ys zs : ℕ → Tup A} : ∀ (l : List (Sym A)),
    (∀ p ∈ vars l, Ed (κ p) (b p) (comp (ys p.1) p.2) (comp (zs p.1) p.2)) →
    Ed ((vars l).map κ).sum ((vars l).map b).sum (spell ys l) (spell zs l)
  | [], _ => .same []
  | Sum.inl a :: l, h => (Ed_spell l h).pre [a]
  | Sum.inr p :: l, h => (h p (by simp [vars])).app (Ed_spell l fun q hq => h q (by simp [vars, hq]))

/-- Componentwise replacement, with the numbers of pieces and of inserted letters added up. -/
def EdT (K β : ℕ) (y z : Tup A) : Prop :=
  ∃ κ b : ℕ → ℕ, (∀ j, Ed (κ j) (b j) (comp y j) (comp z j)) ∧
    ∑ j ∈ range y.length, κ j ≤ K ∧ ∑ j ∈ range y.length, b j ≤ β

theorem EdT_rows {κ b : ℕ × ℕ → ℕ} {ys zs : ℕ → Tup A} (rows : List (List (Sym A))) :
    (∀ p ∈ vars rows.flatten, Ed (κ p) (b p) (comp (ys p.1) p.2) (comp (zs p.1) p.2)) →
    EdT ((vars rows.flatten).map κ).sum ((vars rows.flatten).map b).sum
      (rows.map (spell ys)) (rows.map (spell zs)) := by
  induction rows with
  | nil => intro _; exact ⟨fun _ => 0, fun _ => 0, fun j => .same _, by simp, by simp⟩
  | cons row rows ih =>
    intro h
    simp only [List.flatten_cons, vars_append, List.mem_append, List.map_append,
      List.sum_append] at h ⊢
    obtain ⟨k, c, h1, h2, h3⟩ := ih fun p hp => h p (Or.inr hp)
    refine ⟨fun j => Nat.casesOn j ((vars row).map κ).sum k,
      fun j => Nat.casesOn j ((vars row).map b).sum c, fun j => ?_, ?_, ?_⟩
    · cases j with
      | zero => exact Ed_spell row fun p hp => h p (Or.inl hp)
      | succ j => exact h1 j
    · rw [List.map_cons, List.length_cons, Finset.sum_range_succ', add_comm]
      exact Nat.add_le_add_left h2 _
    · rw [List.map_cons, List.length_cons, Finset.sum_range_succ', add_comm]
      exact Nat.add_le_add_left h3 _

theorem comp_of_ge {y : Tup A} {j : ℕ} (h : y.length ≤ j) : comp y j = [] := by
  simp [comp, List.getElem?_eq_none h]

theorem sum_comp_length (y : Tup A) : ∑ j ∈ range y.length, (comp y j).length = total y := by
  rw [← total_map, comp_range]

theorem sum_ones {α : Type*} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem sum_list_range (g : ℕ → ℕ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dense (hG : Trim G) {T V : ℕ} (hT : ThickLE G T)
    (hV : ∀ X r, (X, r) ∈ G.rules → (vars r.body.flatten).length ≤ V)
    {n : ℕ} {X : N} {y : Tup A} (hy : DerH G n X y) :
    ∀ v, mu G X ≤ v → v ≤ total y →
      ∃ z, Der G X z ∧ EdT (n*V) (n*T) y z ∧ v ≤ total z ∧ total z ≤ v + T := by
  classical
  induction hy with
  | @node n X r hr ys kids ih =>
    intro v hv hvy
    choose s hs hm using mu_attained hG
    have hl : ∀ i < r.rank, (ys i).length = G.fan (r.child i) := fun i hi => (kids i hi).der.length
    have hrT := (ruleMu_le hT hr).2
    have hte := total_eval hr hl
    have hsum : ∑ i ∈ range r.rank, mu G (r.child i) ≤ T := by unfold ruleMu at hrT; omega
    by_cases hc : v ≤ ruleMu G r
    · -- all children are replaced
      refine ⟨r.eval fun i => s (r.child i), .node hr _ fun i _ => hs _, ?_, ?_, ?_⟩
      · have h := EdT_rows (κ := fun _ => 1) (b := fun p => (comp (s (r.child p.1)) p.2).length)
          (ys := ys) (zs := fun i => s (r.child i)) r.body fun p _ => Ed.whole _ _
        obtain ⟨k, c, h1, h2, h3⟩ := h
        refine ⟨k, c, h1, h2.trans ?_, h3.trans ?_⟩
        · have := hV X r hr
          rw [sum_ones]
          nlinarith
        · rw [sum_by_child _ r.rank _ (G.bound _ _ hr)]
          have : ∀ i ∈ range r.rank, (((vars r.body.flatten).filter
              (fun p => decide (p.1 = i))).map
                fun p => (comp (s (r.child p.1)) p.2).length).sum = mu G (r.child i) := by
            intro i hi
            rw [G.ordered _ _ hr i (mem_range.mp hi), List.map_map, ← (hs (r.child i)).length,
              ← hm (r.child i)]
            exact total_eq_sum (s (r.child i))
          rw [Finset.sum_congr rfl this]
          nlinarith
      · rw [total_eval hr fun i _ => (hs _).length]
        simpa only [hm] using hc
      · rw [total_eval hr fun i _ => (hs _).length]
        simp only [hm]
        change ruleMu G r ≤ _
        omega
    · -- the child at which the threshold is crossed
      let t : ℕ → ℕ := fun i => letters r.body.flatten +
        ∑ j ∈ range r.rank, if j < i then mu G (r.child j) else total (ys j)
      have ht0 : t 0 = total (r.eval ys) := by simp [t, hte]
      have htr : t r.rank < v := by
        have : t r.rank = ruleMu G r := by
          simp only [t, ruleMu]
          congr 1
          exact Finset.sum_congr rfl fun j hj => by simp [mem_range.mp hj]
        omega
      have hex : ∃ i, t i < v := ⟨_, htr⟩
      obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i+1 := by
        refine ⟨Nat.find hex - 1, ?_⟩
        have : Nat.find hex ≠ 0 := by
          intro h
          have := Nat.find_spec hex
          rw [h, ht0] at this
          omega
        omega
      have h1 : t (i+1) < v := hi ▸ Nat.find_spec hex
      have h2 : v ≤ t i := by
        have := Nat.find_min hex (m := i) (by omega)
        omega
      have hir : i < r.rank := by
        have := Nat.find_min' hex htr
        omega
      let R := letters r.body.flatten + ∑ j ∈ (range r.rank).erase i,
        if j < i then mu G (r.child j) else total (ys j)
      have e1 : t (i+1) = R + mu G (r.child i) := by
        simp only [t, R]
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr hir)]
        have : ∑ j ∈ (range r.rank).erase i,
            (if j < i+1 then mu G (r.child j) else total (ys j)) =
            ∑ j ∈ (range r.rank).erase i, if j < i then mu G (r.child j) else total (ys j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.ne_of_mem_erase hj
          simp only [show (j < i+1) = (j < i) by simp; omega]
        rw [this]; simp; omega
      have e2 : t i = R + total (ys i) := by
        simp only [t, R]
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr hir)]
        simp; omega
      obtain ⟨z, z1, ⟨k, c, z2, z3, z4⟩, z5, z6⟩ := ih i hir (v-R) (by omega) (by omega)
      let zs : ℕ → Tup A := fun j => if j < i then s (r.child j) else if j = i then z else ys j
      have hzs : ∀ j < r.rank, Der G (r.child j) (zs j) := by
        intro j hj
        by_cases a : j < i
        · simpa [zs, a] using hs _
        · by_cases b : j = i
          · subst b; simpa [zs] using z1
          · simpa [zs, a, b] using (kids j hj).der
      have hzt : total (r.eval zs) = R + total z := by
        rw [total_eval hr fun j hj => (hzs j hj).length, ← Finset.add_sum_erase _ _ (mem_range.mpr hir)]
        have : ∑ j ∈ (range r.rank).erase i, total (zs j) =
            ∑ j ∈ (range r.rank).erase i, if j < i then mu G (r.child j) else total (ys j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj := Finset.ne_of_mem_erase hj
          by_cases a : j < i <;> simp [zs, a, hj, hm]
        rw [this]
        simp only [zs, R, lt_irrefl, if_false, if_true]
        omega
      refine ⟨r.eval zs, .node hr _ hzs, ?_, by omega, by omega⟩
      let κ : ℕ × ℕ → ℕ := fun p => if p.1 < i then 1 else if p.1 = i then k p.2 else 0
      let b : ℕ × ℕ → ℕ := fun p => if p.1 < i then (comp (s (r.child p.1)) p.2).length else
        if p.1 = i then c p.2 else 0
      have h := EdT_rows (κ := κ) (b := b) (ys := ys) (zs := zs) r.body (by
        intro p _
        by_cases a : p.1 < i
        · simp only [κ, b, zs, a, if_true]; exact Ed.whole _ _
        · by_cases b' : p.1 = i
          · simp only [κ, b, zs, b', lt_irrefl, if_false, if_true]; exact z2 _
          · simp only [κ, b, zs, a, b', if_false]; exact .same _)
      obtain ⟨k', c', h3, h4, h5⟩ := h
      have hmem (g : ℕ → ℕ) (j : ℕ) (hj : j < r.rank) (F : ℕ × ℕ → ℕ)
          (hF : ∀ p, p.1 = j → F p = g p.2) :
          (((vars r.body.flatten).filter (fun p => decide (p.1 = j))).map F).sum =
            ∑ l ∈ range (G.fan (r.child j)), g l := by
        rw [G.ordered _ _ hr j hj, List.map_map, ← sum_list_range]
        congr 1
        exact List.map_congr_left fun l _ => hF _ rfl
      refine ⟨k', c', h3, h4.trans ?_, h5.trans ?_⟩
      · have hle : ((vars r.body.flatten).map κ).sum ≤ ((vars r.body.flatten).map fun p =>
            1 + if p.1 = i then k p.2 else 0).sum := by
          refine List.sum_le_sum fun p _ => ?_
          simp only [κ]
          split_ifs <;> omega
        have hs1 : ((vars r.body.flatten).map fun p => 1 + if p.1 = i then k p.2 else 0).sum =
            (vars r.body.flatten).length +
              ((vars r.body.flatten).map fun p => if p.1 = i then k p.2 else 0).sum := by
          rw [List.sum_map_add, sum_ones]
        have hs2 : ((vars r.body.flatten).map fun p => if p.1 = i then k p.2 else 0).sum =
            ∑ l ∈ range (ys i).length, k l := by
          rw [sum_by_child _ r.rank _ (G.bound _ _ hr), Finset.sum_eq_single i, hl i hir]
          · exact hmem k i hir _ fun p hp => by simp [hp]
          · intro j hj hji
            rw [hmem (fun _ => 0) j (mem_range.mp hj) _ fun p hp => by simp [hp, hji]]
            simp
          · intro h; exact (h (mem_range.mpr hir)).elim
        have := hV X r hr
        rw [hs1, hs2] at hle
        calc _ ≤ _ := hle
          _ ≤ V + n * V := by omega
          _ = (n+1)*V := by ring
      · rw [sum_by_child _ r.rank _ (G.bound _ _ hr)]
        have : ∀ j ∈ range r.rank, (((vars r.body.flatten).filter
            (fun p => decide (p.1 = j))).map b).sum ≤
              mu G (r.child j) + if j = i then n*T else 0 := by
          intro j hj
          have hj := mem_range.mp hj
          by_cases a : j < i
          · rw [hmem (fun l => (comp (s (r.child j)) l).length) j hj _ fun p hp => by
              simp [b, hp, a], ← (hs (r.child j)).length, sum_comp_length, hm]
            omega
          · by_cases b' : j = i
            · subst b'
              rw [hmem c j hj _ fun p hp => by simp [b, hp], ← hl j hj]
              simp; omega
            · rw [hmem (fun _ => 0) j hj _ fun p hp => by simp [b, hp, a, b']]
              simp
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (mem_range.mpr hir)]
        calc _ ≤ T + n*T := by omega
          _ = (n+1)*T := by ring

end P13.General
