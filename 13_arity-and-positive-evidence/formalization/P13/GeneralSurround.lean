import P13.GeneralGrammar
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A stronger form of Lemma 2.4(c), printed until 28 December 2026 and not used now. The words around a node can
be replaced by words of polynomial total length that accept every yield of its
head, and every gap that was nonempty stays nonempty.

The printed proof cuts repetitions of a nonterminal with the same set of gaps of
its own yield. Here the same finite set of states is searched by iteration. The
bound proved is C(|V|,f)·τ with C = M(1+FM), F = f+1, M = |V|·2^F. The printed
bound O_f(|V|τ) is linear in |V|. -/
namespace P13.General

open Finset

variable {A N : Type*} {G : Grammar A N}

/-! ### Iterating a monotone operator on a finite power set -/

theorem iterate_stable {α : Type*} [Fintype α] (Φ : Set α → Set α)
    (mono : ∀ U V, U ⊆ V → Φ U ⊆ Φ V) :
    Φ (Φ^[Fintype.card α] ∅) ⊆ Φ^[Fintype.card α] ∅ := by
  classical
  have step (n : ℕ) : Φ^[n] ∅ ⊆ Φ^[n+1] ∅ := by
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact mono _ _ ih
  have key : ∀ n, (∃ k ≤ n, Φ^[k+1] ∅ = Φ^[k] ∅) ∨ n + 1 ≤ (Φ^[n+1] ∅).toFinset.card := by
    intro n
    induction n with
    | zero =>
      by_cases h : Φ^[0+1] ∅ = Φ^[0] ∅
      · exact Or.inl ⟨0, le_rfl, h⟩
      · right
        have : (Φ^[0+1] ∅).toFinset.Nonempty := by
          rw [Set.toFinset_nonempty]
          exact Set.nonempty_iff_ne_empty.mpr h
        simpa using this.card_pos
    | succ n ih =>
      rcases ih with ⟨k, hk, h⟩ | ih
      · exact Or.inl ⟨k, by omega, h⟩
      · by_cases h : Φ^[n+1+1] ∅ = Φ^[n+1] ∅
        · exact Or.inl ⟨n+1, le_rfl, h⟩
        · right
          have hs : (Φ^[n+1] ∅).toFinset ⊂ (Φ^[n+1+1] ∅).toFinset :=
            Set.toFinset_ssubset_toFinset.mpr
              (Set.ssubset_iff_subset_ne.mpr ⟨step _, fun e => h e.symm⟩)
          have := Finset.card_lt_card hs
          omega
  rcases key (Fintype.card α) with ⟨k, hk, h⟩ | h
  · have stable : ∀ m, Φ^[k+m] ∅ = Φ^[k] ∅ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
          ← Function.iterate_succ_apply' Φ k, h]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, stable m, ← Function.iterate_succ_apply' Φ k, h]
  · have := Finset.card_le_univ (Φ^[Fintype.card α+1] ∅).toFinset
    omega

/-! ### Components that have to stay nonempty -/

/-- The components of y listed in p are nonempty. -/
def Keeps {F : ℕ} (y : Tup A) (p : Finset (Fin F)) : Prop := ∀ j ∈ p, comp y j ≠ []

theorem comp_lt {y : Tup A} {j : ℕ} (h : comp y j ≠ []) : j < y.length := by
  by_contra hh
  exact h (by simp [comp, List.getElem?_eq_none (by omega : y.length ≤ j)])

theorem spell_witness (ys : ℕ → Tup A) (l : List (Sym A)) (h : spell ys l ≠ []) :
    (∀ zs : ℕ → Tup A, spell zs l ≠ []) ∨ ∃ p ∈ vars l, comp (ys p.1) p.2 ≠ [] ∧
      ∀ zs : ℕ → Tup A, comp (zs p.1) p.2 ≠ [] → spell zs l ≠ [] := by
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    cases a with
    | inl a => exact Or.inl fun zs => by simp [spell]
    | inr p =>
      by_cases hp : comp (ys p.1) p.2 = []
      · have h' : spell ys l ≠ [] := by simpa [spell, hp] using h
        rcases ih h' with ih | ⟨q, hq, h1, h2⟩
        · exact Or.inl fun zs => by simp [spell, ih zs]
        · exact Or.inr ⟨q, by simp [vars, hq], h1, fun zs hz => by simp [spell, h2 zs hz]⟩
      · exact Or.inr ⟨p, by simp [vars], hp, fun zs hz => by simp [spell, hz]⟩

theorem comp_pre_zero (w : List A) {vs : Tup A} (h : vs ≠ []) :
    comp (pre w vs) 0 = w ++ comp vs 0 := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs => simp [pre, comp]

theorem comp_pre_succ (w : List A) {vs : Tup A} (h : vs ≠ []) (j : ℕ) :
    comp (pre w vs) (j+1) = comp vs (j+1) := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs => simp [pre, comp]

theorem cut_witness (i : ℕ) (ys : ℕ → Tup A) (l : List (Sym A)) :
    ∀ j, comp (cut i ys l) j ≠ [] →
      (∀ zs : ℕ → Tup A, comp (cut i zs l) j ≠ []) ∨
      ∃ p ∈ vars l, p.1 ≠ i ∧ comp (ys p.1) p.2 ≠ [] ∧
        ∀ zs : ℕ → Tup A, comp (zs p.1) p.2 ≠ [] → comp (cut i zs l) j ≠ [] := by
  induction l with
  | nil => intro j h; exact (h (by cases j <;> simp [cut, comp])).elim
  | cons a l ih =>
    intro j h
    cases a with
    | inl a =>
      cases j with
      | zero => exact Or.inl fun zs => by simp [cut, comp_pre_zero _ (cut_ne_nil i zs l)]
      | succ j =>
        simp only [cut, comp_pre_succ _ (cut_ne_nil i ys l)] at h
        rcases ih _ h with ih | ⟨p, hp, h0, h1, h2⟩
        · exact Or.inl fun zs => by
            simpa only [cut, comp_pre_succ _ (cut_ne_nil i zs l)] using ih zs
        · exact Or.inr ⟨p, by simpa [vars] using hp, h0, h1, fun zs hz => by
            simpa only [cut, comp_pre_succ _ (cut_ne_nil i zs l)] using h2 zs hz⟩
    | inr q =>
      by_cases hq : q.1 = i
      · cases j with
        | zero => exact (h (by simp [cut, hq, comp])).elim
        | succ j =>
          have e (zs : ℕ → Tup A) : comp (cut i zs (Sum.inr q :: l)) (j+1) = comp (cut i zs l) j := by
            simp [cut, hq, comp]
          rw [e] at h
          rcases ih _ h with ih | ⟨p, hp, h0, h1, h2⟩
          · exact Or.inl fun zs => by rw [e]; exact ih zs
          · exact Or.inr ⟨p, by simp [vars, hp], h0, h1, fun zs hz => by rw [e]; exact h2 zs hz⟩
      · cases j with
        | succ j =>
          have e (zs : ℕ → Tup A) :
              comp (cut i zs (Sum.inr q :: l)) (j+1) = comp (cut i zs l) (j+1) := by
            simp only [cut, hq, if_false, comp_pre_succ _ (cut_ne_nil i zs l)]
          rw [e] at h
          rcases ih _ h with ih | ⟨p, hp, h0, h1, h2⟩
          · exact Or.inl fun zs => by rw [e]; exact ih zs
          · exact Or.inr ⟨p, by simp [vars, hp], h0, h1, fun zs hz => by rw [e]; exact h2 zs hz⟩
        | zero =>
          have e (zs : ℕ → Tup A) : comp (cut i zs (Sum.inr q :: l)) 0 =
              comp (zs q.1) q.2 ++ comp (cut i zs l) 0 := by
            simp only [cut, hq, if_false, comp_pre_zero _ (cut_ne_nil i zs l)]
          by_cases hc : comp (ys q.1) q.2 = []
          · rw [e, hc, List.nil_append] at h
            rcases ih _ h with ih | ⟨p, hp, h0, h1, h2⟩
            · exact Or.inl fun zs => by rw [e]; simp [ih zs]
            · exact Or.inr ⟨p, by simp [vars, hp], h0, h1, fun zs hz => by
                rw [e]; simp [h2 zs hz]⟩
          · exact Or.inr ⟨q, by simp [vars], hq, hc, fun zs hz => by rw [e]; simp [hz]⟩

/-- Split a set of requirements among the children. Each required component is
charged to one variable at most. -/
theorem distribute {F K : ℕ} (p : Finset (Fin F)) (c : Fin F → Option (ℕ × ℕ)) :
    let q : ℕ → Finset (Fin K) := fun i =>
      univ.filter fun k => ∃ j ∈ p, c j = some (i, k.val)
    ∀ I : Finset ℕ, ∑ i ∈ I, (q i).card ≤ p.card := by
  classical
  intro q I
  have hq (i : ℕ) : (q i).card ≤ (p.filter fun j => ∃ k, c j = some (i, k)).card := by
    have hs : (q i).image (fun k => k.val) ⊆
        (p.filter fun j => ∃ k, c j = some (i, k)).image
          (fun j => ((c j).getD (0,0)).2) := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨j, hj, hc⟩ := (mem_filter.mp hk).2
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, _, hc⟩, by simp [hc]⟩
    calc (q i).card = ((q i).image (fun k => k.val)).card :=
          (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ _ := card_le_card hs
      _ ≤ _ := card_image_le
  calc ∑ i ∈ I, (q i).card ≤ ∑ i ∈ I, (p.filter fun j => ∃ k, c j = some (i, k)).card :=
        Finset.sum_le_sum fun i _ => hq i
    _ = (I.biUnion fun i => p.filter fun j => ∃ k, c j = some (i, k)).card := by
        refine (card_biUnion ?_).symm
        intro i _ i' _ hne
        refine disjoint_left.mpr fun j hj hj' => hne ?_
        obtain ⟨_, k, hk⟩ := mem_filter.mp hj
        obtain ⟨_, k', hk'⟩ := mem_filter.mp hj'
        have := hk.symm.trans hk'
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this.1
    _ ≤ p.card := card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)

/-! ### Short yields with prescribed nonempty components -/

section Yields
variable (G) (F : ℕ)

abbrev State (N : Type*) (F : ℕ) := N × Finset (Fin F)

def YStep (T : Set (State N F)) : Set (State N F) :=
  {x | ∃ r, (x.1, r) ∈ G.rules ∧ ∃ q : ℕ → Finset (Fin F),
    (∀ i < r.rank, q i ≠ ∅ → (r.child i, q i) ∈ T) ∧
    ∑ i ∈ range r.rank, (q i).card ≤ x.2.card ∧
    ∀ ys : ℕ → Tup A, (∀ i < r.rank, Keeps (ys i) (q i)) → Keeps (r.eval ys) x.2}

theorem YStep_mono (U V : Set (State N F)) (h : U ⊆ V) : YStep G F U ⊆ YStep G F V := by
  rintro x ⟨r, hr, q, h1, h2, h3⟩
  exact ⟨r, hr, q, fun i hi hq => h (h1 i hi hq), h2, h3⟩

variable {G F}

/-- Every state found after n steps has a yield of length at most |p|·n·τ. -/
theorem YStep_short (hG : Trim G) {T : ℕ} (hT : ThickLE G T) (n : ℕ) :
    ∀ x ∈ (YStep G F)^[n] ∅, x.2 ≠ ∅ →
      ∃ y, Der G x.1 y ∧ Keeps y x.2 ∧ total y ≤ x.2.card * n * T := by
  classical
  induction n with
  | zero => intro x hx; exact hx.elim
  | succ n ih =>
    intro x hx hne
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨r, hr, q, h1, h2, h3⟩ := hx
    have hz : ∀ i, ∃ z, i < r.rank → Der G (r.child i) z ∧ Keeps z (q i) ∧
        total z ≤ mu G (r.child i) + (q i).card * n * T := by
      intro i
      by_cases hi : i < r.rank
      · by_cases hq : q i = ∅
        · obtain ⟨z, hz, hm⟩ := mu_attained hG (r.child i)
          exact ⟨z, fun _ => ⟨hz, by simp [Keeps, hq], by omega⟩⟩
        · obtain ⟨z, hz, hk, hl⟩ := ih _ (h1 i hi hq) hq
          exact ⟨z, fun _ => ⟨hz, hk, hl.trans (Nat.le_add_left _ _)⟩⟩
      · exact ⟨[], fun h => (hi h).elim⟩
    choose z hz using hz
    refine ⟨r.eval z, Der.node hr z fun i hi => (hz i hi).1, h3 z fun i hi => (hz i hi).2.1, ?_⟩
    rw [total_eval hr fun i hi => (hz i hi).1.length]
    have hs : ∑ i ∈ range r.rank, total (z i) ≤
        ∑ i ∈ range r.rank, (mu G (r.child i) + (q i).card * n * T) :=
      Finset.sum_le_sum fun i hi => (hz i (mem_range.mp hi)).2.2
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    have hμ := (ruleMu_le hT hr).2
    unfold ruleMu at hμ
    have hq : (∑ i ∈ range r.rank, (q i).card) * n * T ≤ x.2.card * n * T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    have hc : 1 ≤ x.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hT1 : T ≤ x.2.card * T := Nat.le_mul_of_pos_left _ hc
    have : x.2.card * (n+1) * T = x.2.card * n * T + x.2.card * T := by ring
    omega

theorem child_index {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {p : ℕ × ℕ}
    (hp : p ∈ vars r.body.flatten) : p.1 < r.rank ∧ p.2 < G.fan (r.child p.1) := by
  have h1 := G.bound _ _ hr p hp
  refine ⟨h1, ?_⟩
  have : p ∈ (vars r.body.flatten).filter (fun q => decide (q.1 = p.1)) := by simp [hp]
  rw [G.ordered _ _ hr _ h1] at this
  obtain ⟨j, hj, he⟩ := List.mem_map.mp this
  rw [← he]
  exact List.mem_range.mp hj

/-- Every pattern of a yield is found. -/
theorem YStep_complete (hF : ∀ X, G.fan X ≤ F) {T : Set (State N F)} (hT : YStep G F T ⊆ T)
    {X : N} {y : Tup A} (hy : Der G X y) : ∀ p : Finset (Fin F), Keeps y p → (X, p) ∈ T := by
  classical
  induction hy with
  | @node X r hr ys kids ih =>
    intro p hp
    apply hT
    have hw : ∀ j : Fin F, ∃ c : Option (ℕ × ℕ), j ∈ p →
        (∀ q, c = some q → q.1 < r.rank ∧ q.2 < F ∧ comp (ys q.1) q.2 ≠ []) ∧
        ∀ zs : ℕ → Tup A, (∀ q, c = some q → comp (zs q.1) q.2 ≠ []) → comp (r.eval zs) j ≠ [] := by
      intro j
      by_cases hj : j ∈ p
      · have hc := hp j hj
        have hlt := comp_lt hc
        rw [Rule.eval, List.length_map] at hlt
        have e (zs : ℕ → Tup A) : comp (r.eval zs) j = spell zs r.body[j.val] := by
          simp [comp, Rule.eval, List.getElem?_eq_getElem hlt]
        rw [e] at hc
        rcases spell_witness ys _ hc with h | ⟨q, hq, h1, h2⟩
        · exact ⟨none, fun _ => ⟨by simp, fun zs _ => by rw [e]; exact h zs⟩⟩
        · refine ⟨some q, fun _ => ⟨?_, fun zs hz => by rw [e]; exact h2 zs (hz q rfl)⟩⟩
          rintro _ ⟨⟩
          have hm : q ∈ vars r.body.flatten := by
            obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.getElem_mem hlt)
            rw [hl]
            simp [vars_append, hq]
          have := child_index hr hm
          exact ⟨this.1, this.2.trans_le (hF _), h1⟩
      · exact ⟨none, fun h => (hj h).elim⟩
    choose c hc using hw
    refine ⟨r, hr, fun i => univ.filter fun k => ∃ j ∈ p, c j = some (i, k.val), ?_,
      distribute (K := F) p c _, ?_⟩
    · intro i hi _
      refine ih i hi _ ?_
      intro k hk
      obtain ⟨j, hj, he⟩ := (mem_filter.mp hk).2
      exact ((hc j hj).1 _ he).2.2
    · intro zs hz j hj
      refine (hc j hj).2 zs fun q hq => ?_
      have hh := (hc j hj).1 q hq
      exact hz q.1 hh.1 ⟨q.2, hh.2.1⟩ (mem_filter.mpr ⟨mem_univ _, j, hj, by simp [hq]⟩)

/-- Yields with prescribed nonempty components, of length at most |p|·M·τ. -/
theorem short_yield [Fintype N] (hG : Trim G) (hF : ∀ X, G.fan X ≤ F) {T : ℕ} (hT : ThickLE G T)
    {X : N} {y : Tup A} (hy : Der G X y) (p : Finset (Fin F)) (hp : Keeps y p) :
    ∃ z, Der G X z ∧ Keeps z p ∧
      total z ≤ mu G X + p.card * Fintype.card (State N F) * T := by
  by_cases h : p = ∅
  · obtain ⟨z, hz, hm⟩ := mu_attained hG X
    exact ⟨z, hz, by simp [Keeps, h], by omega⟩
  · obtain ⟨z, h1, h2, h3⟩ := YStep_short hG hT _ (X, p)
      (YStep_complete hF (iterate_stable _ (YStep_mono G F)) hy p hp) h
    exact ⟨z, h1, h2, h3.trans (Nat.le_add_left _ _)⟩

end Yields

/-! ### Short surroundings -/

section Surroundings
variable (G) (F : ℕ)

def CStep (T : Set (State N F)) : Set (State N F) :=
  {x | (x.1 = G.start ∧ x.2 = ∅) ∨ ∃ X p r i, (X, p) ∈ T ∧ (X, r) ∈ G.rules ∧ i < r.rank ∧
    x.1 = r.child i ∧ ∃ q : ℕ → Finset (Fin F),
    (∀ k < r.rank, k ≠ i → ∃ y, Der G (r.child k) y ∧ Keeps y (q k)) ∧
    ∑ k ∈ (range r.rank).erase i, (q k).card ≤ F ∧
    ∀ (vs : Tup A) (ys : ℕ → Tup A), Keeps vs p →
      (∀ k < r.rank, k ≠ i → Keeps (ys k) (q k)) → Keeps (down vs r i ys) x.2}

theorem CStep_mono (U V : Set (State N F)) (h : U ⊆ V) : CStep G F U ⊆ CStep G F V := by
  rintro x (hx | ⟨X, p, r, i, h1, h2⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨X, p, r, i, h h1, h2⟩

variable {G F}

theorem CStep_short [Fintype N] (hG : Trim G) (hF : ∀ X, G.fan X ≤ F) {T : ℕ}
    (hT : ThickLE G T) (n : ℕ) :
    ∀ x ∈ (CStep G F)^[n] ∅, ∃ vs, Ctx G x.1 vs ∧ Keeps vs x.2 ∧
      total vs ≤ n * (T + F * Fintype.card (State N F) * T) := by
  classical
  induction n with
  | zero => intro x hx; exact hx.elim
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨X, p, r, i, hX, hr, hi, he, q, hq, hs, hk⟩
    · exact ⟨[[], []], h1 ▸ Ctx.root, by simp [Keeps, h2], by simp [total]⟩
    · obtain ⟨vs, hv, hvk, hvl⟩ := ih _ hX
      have hz : ∀ k, ∃ z, k < r.rank → k ≠ i → Der G (r.child k) z ∧ Keeps z (q k) ∧
          total z ≤ mu G (r.child k) + (q k).card * Fintype.card (State N F) * T := by
        intro k
        by_cases h : k < r.rank ∧ k ≠ i
        · obtain ⟨y, hy, hyk⟩ := hq k h.1 h.2
          obtain ⟨z, hz⟩ := short_yield hG hF hT hy (q k) hyk
          exact ⟨z, fun _ _ => hz⟩
        · exact ⟨[], fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
      choose z hz using hz
      refine ⟨down vs r i z, he ▸ Ctx.step hv hr hi z fun k h1 h2 => (hz k h1 h2).1,
        hk vs z hvk fun k h1 h2 => (hz k h1 h2).2.1, ?_⟩
      rw [total_down hr hi hv.length fun k h1 h2 => (hz k h1 h2).1.length]
      have hs1 : ∑ k ∈ (range r.rank).erase i, total (z k) ≤ ∑ k ∈ (range r.rank).erase i,
          (mu G (r.child k) + (q k).card * Fintype.card (State N F) * T) :=
        Finset.sum_le_sum fun k h =>
          (hz k (mem_range.mp (mem_of_mem_erase h)) (ne_of_mem_erase h)).2.2
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs1
      have hs2 : ∑ k ∈ (range r.rank).erase i, mu G (r.child k) ≤
          ∑ k ∈ range r.rank, mu G (r.child k) :=
        Finset.sum_le_sum_of_subset (erase_subset _ _)
      have hs3 : (∑ k ∈ (range r.rank).erase i, (q k).card) * Fintype.card (State N F) * T ≤
          F * Fintype.card (State N F) * T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
      have hμ := (ruleMu_le hT hr).2
      unfold ruleMu at hμ
      rw [Nat.succ_mul]
      omega

theorem CStep_complete (hF : ∀ X, G.fan X + 1 ≤ F) {T : Set (State N F)} (hT : CStep G F T ⊆ T)
    {X : N} {vs : Tup A} (hv : Ctx G X vs) :
    ∀ p : Finset (Fin F), Keeps vs p → (X, p) ∈ T := by
  classical
  induction hv with
  | root =>
    intro p hp
    apply hT
    refine Or.inl ⟨rfl, Finset.eq_empty_of_forall_not_mem fun j hj => hp j hj ?_⟩
    rcases j with ⟨_ | _ | j, hj⟩ <;> simp [comp]
  | @step X vs hX r hr i hi ys kids ih =>
    intro p' hp'
    apply hT
    have hlen := hX.length
    let l := join r.rank 0 r.body
    have hjoin : ∀ (rows : List (List (Sym A))) (g : ℕ), ∀ q ∈ vars (join r.rank g rows),
        q.1 = r.rank ∨ q ∈ vars rows.flatten := by
      intro rows
      induction rows with
      | nil => intro g q hq; exact Or.inl (by simp [join, vars] at hq; simp [hq])
      | cons row rows ih =>
        intro g q hq
        simp only [join, vars, vars_append, List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | hq | hq
        · exact Or.inl rfl
        · exact Or.inr (by simp [vars_append, hq])
        · rcases ih _ q hq with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [vars_append, h])
    have hw : ∀ j : Fin F, ∃ c : Option (ℕ × ℕ), j ∈ p' →
        (∀ q, c = some q → q.1 ≠ i ∧ q.1 ≤ r.rank ∧ q.2 < F ∧
          comp (Function.update ys r.rank vs q.1) q.2 ≠ []) ∧
        ∀ (us : Tup A) (zs : ℕ → Tup A),
          (∀ q, c = some q → comp (Function.update zs r.rank us q.1) q.2 ≠ []) →
          comp (down us r i zs) j ≠ [] := by
      intro j
      by_cases hj : j ∈ p'
      · rcases cut_witness i _ l j (hp' j hj) with h | ⟨q, hq, h0, h1, h2⟩
        · exact ⟨none, fun _ => ⟨by simp, fun us zs _ => h _⟩⟩
        · refine ⟨some q, fun _ => ⟨?_, fun us zs hz => h2 _ (hz q rfl)⟩⟩
          rintro _ ⟨⟩
          refine ⟨h0, ?_, ?_, h1⟩
          · rcases hjoin _ _ q hq with h | h
            · exact h.le
            · exact (child_index hr h).1.le
          · have hl := comp_lt h1
            by_cases hR : q.1 = r.rank
            · rw [hR, Function.update_self, hlen] at hl
              exact hl.trans_le (hF _)
            · rcases hjoin _ _ q hq with h | h
              · exact (hR h).elim
              · have := (child_index hr h).2
                have := hF (r.child q.1)
                omega
      · exact ⟨none, fun h => (hj h).elim⟩
    choose c hc using hw
    let q : ℕ → Finset (Fin F) := fun k => univ.filter fun m => ∃ j ∈ p', c j = some (k, m.val)
    refine Or.inr ⟨X, q r.rank, r, i, ih _ ?_, hr, hi, rfl, q, ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨j, hj, he⟩ := (mem_filter.mp hm).2
      simpa using ((hc j hj).1 _ he).2.2.2
    · intro k hk hki
      refine ⟨ys k, kids k hk hki, fun m hm => ?_⟩
      obtain ⟨j, hj, he⟩ := (mem_filter.mp hm).2
      have := ((hc j hj).1 _ he).2.2.2
      rwa [Function.update_of_ne (by simpa using hk.ne)] at this
    · refine (distribute (K := F) p' c _).trans ?_
      simpa using Finset.card_le_univ p'
    · intro us zs hu hz j hj
      refine (hc j hj).2 us zs fun k hk => ?_
      obtain ⟨h0, h1, h2, _⟩ := (hc j hj).1 k hk
      have hmem : (⟨k.2, h2⟩ : Fin F) ∈ q k.1 := mem_filter.mpr ⟨mem_univ _, j, hj, by simp [hk]⟩
      by_cases hR : k.1 = r.rank
      · rw [hR, Function.update_self]
        rw [hR] at hmem
        exact hu _ hmem
      · rw [Function.update_of_ne hR]
        exact hz k.1 (by omega) h0 _ hmem

/-- The earlier Lemma 2.4(c). Around every node there are words of polynomial total length
that accept all yields of its head and keep every nonempty gap nonempty. -/
theorem short_surrounding [Fintype N] (hG : Trim G) {f T : ℕ} (hF : ∀ X, G.fan X ≤ f)
    (hT : ThickLE G T) {X : N} {vs : Tup A} (hv : Ctx G X vs) :
    let M := Fintype.card N * 2^(f+1)
    ∃ us, Ctx G X us ∧ us.length = vs.length ∧ (∀ y, Der G X y → fill us y ∈ lang G) ∧
      (∀ j, comp vs j ≠ [] → comp us j ≠ []) ∧
      total us ≤ M * (T + (f+1) * M * T) := by
  classical
  intro M
  let p : Finset (Fin (f+1)) := univ.filter fun j => comp vs j ≠ []
  obtain ⟨us, h1, h2, h3⟩ := CStep_short (F := f+1) hG (fun X => (hF X).trans (Nat.le_succ f)) hT _
    (X, p) (CStep_complete (fun X => Nat.succ_le_succ (hF X))
      (iterate_stable _ (CStep_mono G (f+1))) hv p fun j hj => (mem_filter.mp hj).2)
  have hM : Fintype.card (State N (f+1)) = M := by simp [State, M]
  rw [hM] at h3
  refine ⟨us, h1, h1.length.trans hv.length.symm, fun y hy => h1.accepts hy, fun j hj => ?_, h3⟩
  have hlt := comp_lt hj
  rw [hv.length] at hlt
  have hj' : j < f+1 := hlt.trans_le (Nat.succ_le_succ (hF X))
  exact h2 ⟨j, hj'⟩ (mem_filter.mpr ⟨mem_univ _, hj⟩)

end Surroundings
end P13.General
