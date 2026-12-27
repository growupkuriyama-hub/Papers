import P13.GeneralGrammar
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The last inequality of Lemma 2.4(b), τ_rule ≤ |G|(1+τ_nt), and Lemma 2.4(c), for
arbitrary MCFGs. The path to a rule visits distinct nonterminals. -/
namespace P13.General

open Finset

variable {A N : Type*} {G : Grammar A N}

/-- Cost of a list of rules. -/
noncomputable def pathCost (G : Grammar A N) (l : List (N × Rule A N)) : ℕ :=
  (l.map fun x => ruleMu G x.2).sum

/-- Every nonterminal is reached along rules with distinct heads, and the words
around it cost no more than those rules. -/
theorem distinct_path (hG : Trim G) {X : N} {vs : Tup A} (hv : Ctx G X vs) :
    ∃ l : List (N × Rule A N), (∀ x ∈ l, x ∈ G.rules) ∧ (l.map Prod.fst).Nodup ∧
      (∀ l₁ Z r l₂, l = l₁ ++ (Z, r) :: l₂ → ∃ us, Ctx G Z us ∧ total us ≤ pathCost G l₁) ∧
      X ∉ l.map Prod.fst ∧ ∃ us, Ctx G X us ∧ total us ≤ pathCost G l := by
  classical
  choose y hy hm using mu_attained hG
  induction hv with
  | root => exact ⟨[], by simp, by simp, by simp, by simp, _, Ctx.root, by simp [total]⟩
  | @step X vs hX r hr i hi ys kids ih =>
    obtain ⟨l, h1, h2, h3, h4, us, hu, hc⟩ := ih
    have hnew : ∃ us, Ctx G (r.child i) us ∧ total us ≤ pathCost G (l ++ [(X, r)]) := by
      refine ⟨down us r i fun k => y (r.child k), Ctx.step hu hr hi _ fun k _ _ => hy _, ?_⟩
      rw [total_down hr hi hu.length fun k _ _ => (hy _).length]
      have e := Finset.add_sum_erase (range r.rank) (fun k => mu G (r.child k)) (mem_range.mpr hi)
      simp only [hm, pathCost, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, ruleMu] at *
      omega
    by_cases hmem : r.child i ∈ (l ++ [(X, r)]).map Prod.fst
    · -- cut back to the earlier visit
      obtain ⟨⟨Z, r'⟩, hz, he⟩ := List.mem_map.mp hmem
      obtain rfl : Z = r.child i := he
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hz
        have hn := h2
        rw [hl, List.map_append, List.map_cons] at hn
        refine ⟨l₁, fun x hx => h1 x (by simp [hl, hx]), (List.nodup_append.mp hn).1, ?_, ?_,
          h3 l₁ _ r' l₂ hl⟩
        · rintro l₃ Z r'' l₄ rfl
          exact h3 l₃ Z r'' (l₄ ++ (r.child i, r') :: l₂) (by simp [hl])
        · intro hh
          exact (List.nodup_append.mp hn).2.2 hh (by simp)
      · have e : r.child i = X := congrArg Prod.fst (List.mem_singleton.mp hz)
        rw [e]
        exact ⟨l, h1, h2, h3, h4, us, hu, hc⟩
    · refine ⟨l ++ [(X, r)], ?_, ?_, ?_, hmem, hnew⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h1 x hx
        · rw [List.mem_singleton.mp hx]; exact hr
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨h2, by simp, ?_⟩
        intro a ha hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        exact h4 (hb ▸ ha)
      · intro l₁ Z r' l₂ hl
        rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, x, rfl⟩
        · have hh := List.append_inj' hl rfl
          obtain ⟨rfl, hh⟩ := hh
          obtain ⟨rfl, rfl⟩ : X = Z ∧ r = r' := by simpa using hh
          exact ⟨us, hu, hc⟩
        · refine h3 l₁ Z r' l₃ ?_
          have : l ++ [(X, r)] = (l₁ ++ (Z, r') :: l₃) ++ [x] := by simpa using hl
          exact (List.append_inj' this rfl).1

theorem pathCost_le {T : ℕ} (hT : ThickLE G T) : ∀ l : List (N × Rule A N),
    (∀ x ∈ l, x ∈ G.rules) → pathCost G l ≤ l.length * T
  | [], _ => by simp [pathCost]
  | x :: l, h => by
    have hx := (ruleMu_le hT (h x (by simp))).2
    have ih := pathCost_le hT l fun z hz => h z (by simp [hz])
    have e : pathCost G (x :: l) = ruleMu G x.2 + pathCost G l := by simp [pathCost]
    rw [e, List.length_cons, Nat.succ_mul]
    omega

/-- Lemma 2.4(c): every nonterminal has words around it of total length at most |V|·τ. -/
theorem short_around [Fintype N] (hG : Trim G) {T : ℕ} (hT : ThickLE G T) {X : N} :
    ∃ us, Ctx G X us ∧ us.length = G.fan X + 1 ∧ (∀ y, Der G X y → fill us y ∈ lang G) ∧
      total us ≤ Fintype.card N * T := by
  classical
  obtain ⟨vs, hv⟩ := hG.occurs X
  obtain ⟨l, h1, h2, _, _, us, hu, hc⟩ := distinct_path hG hv
  refine ⟨us, hu, hu.length, fun y hy => hu.accepts hy, hc.trans ?_⟩
  have hl : l.length ≤ Fintype.card N := by simpa using h2.length_le_card
  exact (pathCost_le hT l h1).trans (Nat.mul_le_mul_right T hl)

/-- The size |G| of Definition 2.3, for a finite list of the rules. -/
def size [Fintype N] (P : Finset (N × Rule A N)) : ℕ :=
  Fintype.card N + ∑ x ∈ P, (1 + x.2.rank + (x.2.body.flatten).length)

theorem letters_le_length (l : List (Sym A)) : letters l ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [letters] <;> omega

/-- Lemma 2.4(b): if μ(A) ≤ t for every nonterminal, then the rule thickness is
at most |G|(1+t). -/
theorem thick_le_size [Fintype N] (hG : Trim G) (P : Finset (N × Rule A N))
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) {t : ℕ} (ht : ∀ X, mu G X ≤ t) :
    ThickLE G (size P * (1 + t)) := by
  classical
  have hN : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
  refine ⟨Nat.mul_pos (Nat.add_pos_left hN _) (by omega), fun X r hr => ?_⟩
  choose y hy hm using mu_attained hG
  obtain ⟨vs, hv⟩ := hG.occurs X
  obtain ⟨l, h1, h2, _, h4, us, hu, hc⟩ := distinct_path hG hv
  have hD := Der.node hr (fun i => y (r.child i)) fun i _ => hy _
  refine ⟨us, fun i => y (r.child i), hu, fun i _ => hy _, ?_⟩
  rw [length_fill (by rw [hu.length, hD.length]), total_eval hr fun i _ => (hy _).length]
  simp only [hm]
  change total us + ruleMu G r ≤ _
  have hnd : ((X, r) :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => h4 (List.mem_map.mpr ⟨_, h, rfl⟩), ?_⟩
    exact List.Nodup.of_map _ h2
  have hs : pathCost G ((X, r) :: l) ≤ ∑ x ∈ P, ruleMu G x.2 := by
    have : pathCost G ((X, r) :: l) = ∑ x ∈ ((X, r) :: l).toFinset, ruleMu G x.2 := by
      rw [List.sum_toFinset _ hnd]; rfl
    rw [this]
    refine Finset.sum_le_sum_of_subset fun x hx => (hP x).mp ?_
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hx
    · exact hr
    · exact h1 x hx
  have hb : ∑ x ∈ P, ruleMu G x.2 ≤
      ∑ x ∈ P, (1 + x.2.rank + (x.2.body.flatten).length) * (1 + t) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have a := letters_le_length x.2.body.flatten
    have b : ∑ i ∈ range x.2.rank, mu G (x.2.child i) ≤ x.2.rank * t := by
      simpa using Finset.sum_le_card_nsmul (range x.2.rank) _ t fun i _ => ht _
    unfold ruleMu
    calc letters x.2.body.flatten + ∑ i ∈ range x.2.rank, mu G (x.2.child i)
        ≤ (x.2.body.flatten).length * 1 + x.2.rank * t := by omega
      _ ≤ (1 + x.2.rank + (x.2.body.flatten).length) * 1 +
          (1 + x.2.rank + (x.2.body.flatten).length) * t :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  rw [← Finset.sum_mul] at hb
  have e : pathCost G ((X, r) :: l) = ruleMu G r + pathCost G l := by simp [pathCost]
  have : (∑ x ∈ P, (1 + x.2.rank + (x.2.body.flatten).length)) * (1 + t) ≤ size P * (1 + t) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  omega

end P13.General
