import P13.PrintedCount

/-! Bounds on the witness set of Section 3.2 that hold for every typing and every number of holes.

After Proposition 3.8: the cost is at most 2^{O(|G|)}, also when h = 1 and TC(s) fails.
End of Section 7.5: for grammars of rank one the cost is polynomial in |G| alone.

Every symbol gets a yield by a rule whose children have a smaller least height, and a context
from a parent with a smaller distance to the start. So each symbol contributes at most once. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General
open P13.TupleContext hiding fill

variable {A S N : Type*}

/-! ### Levels -/

section Levels
variable {M : Type*}

/-- The symbols with a derivation of height at most n. -/
def Lev (P : Set (M × Rule A M)) : ℕ → Set M
  | 0 => ∅
  | n+1 => {σ | ∃ ρ, (σ, ρ) ∈ P ∧ ∀ i < ρ.rank, ρ.child i ∈ Lev P n}

theorem lev_succ (P : Set (M × Rule A M)) : ∀ n, Lev P n ⊆ Lev P (n+1)
  | 0 => Set.empty_subset _
  | n+1 => by
    rintro σ ⟨ρ, h1, h2⟩
    exact ⟨ρ, h1, fun i hi => lev_succ P n (h2 i hi)⟩

theorem lev_mono (P : Set (M × Rule A M)) {m n : ℕ} (h : m ≤ n) : Lev P m ⊆ Lev P n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (lev_succ P _)

theorem lev_of_yield {P : Set (M × Rule A M)} {σ : M} {x : Tup A} (h : Yield P σ x) :
    ∃ n, σ ∈ Lev P n := by
  induction h with
  | @node σ ρ hρ zs _ ih =>
    choose! n hn using ih
    refine ⟨(range ρ.rank).sup n + 1, ρ, hρ, fun i hi => ?_⟩
    exact lev_mono P (Finset.le_sup (f := n) (mem_range.mpr hi)) (hn i hi)

/-- Each symbol with a yield has a rule whose children have a smaller level. -/
theorem descending {P : Set (M × Rule A M)} {V : Set M} (hV : ∀ σ ∈ V, ∃ x, Yield P σ x) :
    ∃ (lv : M → ℕ) (R : M → Rule A M), ∀ σ ∈ V, (σ, R σ) ∈ P ∧
      ∀ i < (R σ).rank, (R σ).child i ∈ V → lv ((R σ).child i) < lv σ := by
  classical
  have hlev : ∀ σ ∈ V, ∃ n, σ ∈ Lev P n := fun σ hσ => (hV σ hσ).elim fun _ h => lev_of_yield h
  let lv : M → ℕ := fun σ => if h : ∃ n, σ ∈ Lev P n then Nat.find h else 0
  have key : ∀ σ ∈ V, ∃ ρ, (σ, ρ) ∈ P ∧ ∀ i < ρ.rank, ρ.child i ∈ V → lv (ρ.child i) < lv σ := by
    intro σ hσ
    have h := hlev σ hσ
    have e : lv σ = Nat.find h := dif_pos h
    have hs := Nat.find_spec h
    rw [← e] at hs
    rcases hn : lv σ with _ | n
    · rw [hn] at hs; exact hs.elim
    · rw [hn] at hs
      obtain ⟨ρ, h1, h2⟩ := hs
      refine ⟨ρ, h1, fun i hi _ => ?_⟩
      have h3 : ∃ n, ρ.child i ∈ Lev P n := ⟨n, h2 i hi⟩
      have e3 : lv (ρ.child i) = Nat.find h3 := dif_pos h3
      rw [e3]
      exact Nat.lt_succ_of_le (Nat.find_min' h3 (h2 i hi))
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨lv, fun σ => isEmptyElim σ, fun σ => isEmptyElim σ⟩
  haveI : Nonempty (Rule A M) := ⟨⟨0, fun _ => Classical.arbitrary M, []⟩⟩
  choose! R hR using key
  exact ⟨lv, R, hR⟩

end Levels

variable [Semigroup S] {G : Grammar A N} {s : PosWord A →ₙ* S}

/-- The length of a yield: the letters of the rule and the yields of the children. -/
theorem total_refined {σ : Symb N S} {ρ : Rule A (Symb N S)} (hπ : (σ, ρ) ∈ PM G s) {zs : ℕ → Tup A}
    (hz : ∀ n < ρ.rank, Yield (PM G s) (ρ.child n) (zs n)) :
    total (ρ.eval zs) = letters ρ.body.flatten + ∑ i ∈ range ρ.rank, total (zs i) := by
  have hT := rule_tpl hπ hz
  rw [Rule.eval, total_rows, sum_by_child _ ρ.rank _ hT.bnd]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hT.ord i (mem_range.mp hi), List.map_map]
  exact total_eq_sum (zs i)

/-- A rule of P^M comes from a rule of G with the same nonterminal as head. -/
theorem rule_source {σ : Symb N S} {ρ : Rule A (Symb N S)} (h : (σ, ρ) ∈ PM G s) :
    ∃ r, (σ.1, r) ∈ G.rules ∧ ρ.rank ≤ r.rank ∧
      letters ρ.body.flatten = letters r.body.flatten := by
  obtain ⟨X, r, vs, ys, hr, hv, kids, _, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨r, hr, kept_length_le r ys, refine_letters hr hv.length kids⟩

/-- The weight 1 + k + a of a rule with k children and a letters. -/
def wt {M : Type*} (ρ : Rule A M) : ℕ := 1 + ρ.rank + letters ρ.body.flatten

/-! ### Short yields -/

/-- Short yields for every symbol: a product over the symbols, and a sum at rank one. -/
theorem short_yields (hV : (VM G s).Finite) : ∃ R : Symb N S → Rule A (Symb N S),
    (∀ σ ∈ VM G s, (σ, R σ) ∈ PM G s) ∧
    (∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ ∏ τ ∈ hV.toFinset, wt (R τ)) ∧
    ((∀ X r, (X, r) ∈ G.rules → r.rank ≤ 1) →
      ∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ ∑ τ ∈ hV.toFinset, wt (R τ)) := by
  classical
  obtain ⟨lv, R, hR⟩ := descending (P := PM G s) (V := VM G s) fun σ hσ => yield_exists hσ
  let below : ℕ → Finset (Symb N S) := fun n => hV.toFinset.filter fun τ => lv τ < n
  have hbelow : ∀ {m n}, m ≤ n → below m ⊆ below n := by
    intro m n h τ hτ
    rw [mem_filter] at hτ ⊢; exact ⟨hτ.1, by omega⟩
  have hsub : ∀ n, below n ⊆ hV.toFinset := fun n => filter_subset _ _
  have hw : ∀ τ, 1 ≤ wt (R τ) := fun τ => by unfold wt; omega
  have hins : ∀ σ ∈ VM G s, σ ∉ below (lv σ) ∧ insert σ (below (lv σ)) ⊆ below (lv σ + 1) := by
    intro σ hσ
    refine ⟨by simp [below], fun τ hτ => ?_⟩
    rcases mem_insert.mp hτ with rfl | hτ
    · simp [below, hσ]
    · exact hbelow (Nat.le_succ _) hτ
  have hp1 : ∀ n, 1 ≤ ∏ τ ∈ below n, wt (R τ) := fun n => Finset.one_le_prod' fun τ _ => hw τ
  refine ⟨R, fun σ hσ => (hR σ hσ).1, ?_, ?_⟩
  · have key : ∀ n, ∀ σ ∈ VM G s, lv σ < n → ∃ x, Yield (PM G s) σ x ∧
        total x ≤ ∏ τ ∈ below (lv σ + 1), wt (R τ) := by
      intro n
      induction n with
      | zero => intro σ _ h; omega
      | succ n ih =>
        intro σ hσ hn
        obtain ⟨h1, h2⟩ := hR σ hσ
        have hc := (rule_symbols h1).2
        have hkid : ∀ i, ∃ x, i < (R σ).rank → Yield (PM G s) ((R σ).child i) x ∧
            total x ≤ ∏ τ ∈ below (lv σ), wt (R τ) := by
          intro i
          by_cases hi : i < (R σ).rank
          · have hl := h2 i hi (hc i hi)
            obtain ⟨x, h3, h4⟩ := ih _ (hc i hi) (by omega)
            exact ⟨x, fun _ => ⟨h3, h4.trans (Finset.prod_le_prod_of_subset_of_one_le' (hbelow hl)
              fun τ _ _ => hw τ)⟩⟩
          · exact ⟨[], fun h => (hi h).elim⟩
        choose zs hz using hkid
        refine ⟨_, .node h1 zs fun i hi => (hz i hi).1, ?_⟩
        rw [total_refined h1 fun i hi => (hz i hi).1]
        obtain ⟨h5, h6⟩ := hins σ hσ
        refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le' h6 fun τ _ _ => hw τ)
        rw [prod_insert h5]
        have h7 : ∑ i ∈ range (R σ).rank, total (zs i) ≤
            (R σ).rank * ∏ τ ∈ below (lv σ), wt (R τ) := by
          simpa using Finset.sum_le_card_nsmul (range (R σ).rank) (fun i => total (zs i)) _
            fun i hi => (hz i (mem_range.mp hi)).2
        have h8 := Nat.le_mul_of_pos_right (letters (R σ).body.flatten) (hp1 (lv σ))
        have e : wt (R σ) * ∏ τ ∈ below (lv σ), wt (R τ) = (∏ τ ∈ below (lv σ), wt (R τ)) +
            (R σ).rank * (∏ τ ∈ below (lv σ), wt (R τ)) +
              letters (R σ).body.flatten * ∏ τ ∈ below (lv σ), wt (R τ) := by
          unfold wt; ring
        rw [e]; omega
    intro σ hσ
    obtain ⟨x, h1, h2⟩ := key _ σ hσ (Nat.lt_succ_self _)
    exact ⟨x, h1, h2.trans (Finset.prod_le_prod_of_subset_of_one_le' (hsub _) fun τ _ _ => hw τ)⟩
  · intro hrank
    have key : ∀ n, ∀ σ ∈ VM G s, lv σ < n → ∃ x, Yield (PM G s) σ x ∧
        total x ≤ ∑ τ ∈ below (lv σ + 1), wt (R τ) := by
      intro n
      induction n with
      | zero => intro σ _ h; omega
      | succ n ih =>
        intro σ hσ hn
        obtain ⟨h1, h2⟩ := hR σ hσ
        have hc := (rule_symbols h1).2
        have hkid : ∀ i, ∃ x, i < (R σ).rank → Yield (PM G s) ((R σ).child i) x ∧
            total x ≤ ∑ τ ∈ below (lv σ), wt (R τ) := by
          intro i
          by_cases hi : i < (R σ).rank
          · have hl := h2 i hi (hc i hi)
            obtain ⟨x, h3, h4⟩ := ih _ (hc i hi) (by omega)
            exact ⟨x, fun _ => ⟨h3, h4.trans (Finset.sum_le_sum_of_subset (hbelow hl))⟩⟩
          · exact ⟨[], fun h => (hi h).elim⟩
        choose zs hz using hkid
        refine ⟨_, .node h1 zs fun i hi => (hz i hi).1, ?_⟩
        rw [total_refined h1 fun i hi => (hz i hi).1]
        obtain ⟨h5, h6⟩ := hins σ hσ
        refine le_trans ?_ (Finset.sum_le_sum_of_subset h6)
        rw [sum_insert h5]
        obtain ⟨r, hr, h7, _⟩ := rule_source h1
        have h8 : ∑ i ∈ range (R σ).rank, total (zs i) ≤ ∑ τ ∈ below (lv σ), wt (R τ) := by
          have := h7.trans (hrank _ _ hr)
          have : (R σ).rank = 0 ∨ (R σ).rank = 1 := by omega
          rcases this with h | h
          · rw [h]; simp
          · rw [h, sum_range_one]; exact (hz 0 (by omega)).2
        unfold wt at *; omega
    intro σ hσ
    obtain ⟨x, h1, h2⟩ := key _ σ hσ (Nat.lt_succ_self _)
    exact ⟨x, h1, h2.trans (Finset.sum_le_sum_of_subset (hsub _))⟩

/-! ### Short contexts -/

/-- The symbols at distance at most n from the start. -/
def Rch (G : Grammar A N) (s : PosWord A →ₙ* S) : ℕ → Set (Symb N S)
  | 0 => {σ | σ ∈ VM G s ∧ σ.1 = G.start ∧ σ.2.2 = ∅}
  | n+1 => Rch G s n ∪ {τ | τ ∈ VM G s ∧ ∃ σ ∈ Rch G s n, ∃ r vs ys, ∃ i < r.rank, (σ.1, r) ∈ G.rules ∧
      Ctx G σ.1 vs ∧ (∀ j < r.rank, Der G (r.child j) (ys j)) ∧ symAt s σ.1 vs (r.eval ys) = σ ∧
        symAt s (r.child i) (down vs r i ys) (ys i) = τ}

theorem rch_mono {m n : ℕ} (h : m ≤ n) : Rch G s m ⊆ Rch G s n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem rch_all {X : N} {vs : Tup A} (h : Ctx G X vs) : ∀ u, Der G X u → NZ u →
    ∃ n, symAt s X vs u ∈ Rch G s n := by
  induction h with
  | root =>
    intro u hu hne
    refine ⟨0, ⟨_, u, .root, hu, rfl, hne⟩, rfl, ?_⟩
    have hl := hu.length
    rw [G.start_fan] at hl
    simp [symAt, gaps, hl]
  | @step X vs hX r hr i hi ys kids ih =>
    intro u hu hne
    let ys' := Function.update ys i u
    have hk : ∀ j < r.rank, Der G (r.child j) (ys' j) := by
      intro j hj
      by_cases h : j = i
      · subst h; simpa [ys'] using hu
      · simp only [ys', Function.update_of_ne h]; exact kids j hj h
    have hD := Der.node hr ys' hk
    have hne' : NZ (r.eval ys') := by
      by_contra h0
      have h1 := total_zero.mpr h0
      rw [total_eval hr fun j hj => (hk j hj).length] at h1
      have h2 : total (ys' i) = 0 := by
        have := (Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ range r.rank, total (ys' j) = 0)) i
          (mem_range.mpr hi)
        exact this
      simp only [ys', Function.update_self] at h2
      exact total_zero.mp h2 hne
    obtain ⟨n, hn⟩ := ih _ hD hne'
    have hd : down vs r i ys' = down vs r i ys := by
      -- the words around child i do not use its own yield
      refine (cut_update i _ _ ?_)
      intro j hj
      by_cases hjR : j = r.rank
      · subst hjR; simp
      · rw [Function.update_of_ne hjR, Function.update_of_ne hjR]
        simp only [ys', Function.update_of_ne hj]
    have hu' : ys' i = u := by simp [ys']
    refine ⟨n+1, Or.inr ⟨⟨_, u, .step hX hr hi ys kids, hu, rfl, hne⟩, _, hn, r, vs, ys', i, hi, hr, hX, hk,
      rfl, by rw [hd, hu']⟩⟩
where
  cut_update (i : ℕ) (ζ ζ' : ℕ → Tup A) (h : ∀ j ≠ i, ζ j = ζ' j) : ∀ {l : List (Sym A)},
      cut i ζ l = cut i ζ' l
    | [] => rfl
    | Sum.inl a :: l => by simp only [cut, cut_update i ζ ζ' h (l := l)]
    | Sum.inr p :: l => by
      simp only [cut, cut_update i ζ ζ' h (l := l)]
      split_ifs with hp
      · rfl
      · rw [h _ hp]

/-- If every symbol has a yield of length at most M, then every symbol has words around it of
total length at most |V^M|·T, where T bounds the letters of a rule and the yields of all but one
child. -/
theorem short_around_symbols (hV : (VM G s).Finite) {M T : ℕ}
    (hM : ∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ M)
    (hTT : ∀ X r, (X, r) ∈ G.rules → letters r.body.flatten + (r.rank - 1) * M ≤ T) :
    ∀ σ ∈ VM G s, ∃ vs, Ctx G σ.1 vs ∧ gaps vs (G.fan σ.1) = σ.2.2 ∧
      total vs ≤ hV.toFinset.card * T := by
  classical
  have hr : ∀ σ ∈ VM G s, ∃ n, σ ∈ Rch G s n := by
    rintro σ ⟨vs, u, h⟩
    have := rch_all (s := s) h.ctx u h.der h.ne
    rwa [h.sym] at this
  let lv : Symb N S → ℕ := fun σ => if h : ∃ n, σ ∈ Rch G s n then Nat.find h else 0
  have hle : ∀ {σ n}, σ ∈ Rch G s n → lv σ ≤ n := by
    intro σ n h
    have h' : ∃ n, σ ∈ Rch G s n := ⟨n, h⟩
    have e : lv σ = Nat.find h' := dif_pos h'
    rw [e]; exact Nat.find_min' h' h
  have hmem : ∀ σ ∈ VM G s, σ ∈ Rch G s (lv σ) := by
    intro σ hσ
    have e : lv σ = Nat.find (hr σ hσ) := dif_pos (hr σ hσ)
    rw [e]; exact Nat.find_spec (hr σ hσ)
  let upto : ℕ → Finset (Symb N S) := fun n => hV.toFinset.filter fun τ => lv τ ≤ n
  have key : ∀ n, ∀ σ ∈ VM G s, lv σ = n → ∃ vs, Ctx G σ.1 vs ∧ gaps vs (G.fan σ.1) = σ.2.2 ∧
      total vs ≤ (upto n).card * T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro τ hτ hn
      have h1 := hmem τ hτ
      rw [hn] at h1
      rcases n with _ | n
      · obtain ⟨_, h2, h3⟩ := h1
        refine ⟨[[], []], h2 ▸ .root, ?_, by simp [total]⟩
        rw [h2, G.start_fan, h3]; simp [gaps]
      · rcases h1 with h1 | ⟨_, σ, hσ, r, vs, ys, i, hi, hr, hv, kids, e1, e2⟩
        · have := hle h1; omega
        · -- replace the yields of the other children by short ones
          have hσl := hle hσ
          have hkid : ∀ j, ∃ u, j < r.rank → Der G (r.child j) u ∧ ty s u = ty s (ys j) ∧
              total u ≤ M := by
            intro j
            by_cases hj : j < r.rank
            · by_cases hnz : NZ (ys j)
              · have hat : symAt s (r.child j) (down vs r j ys) (ys j) ∈ VM G s :=
                  ⟨_, _, .step hv hr hj ys fun k hk _ => kids k hk, kids j hj, rfl, hnz⟩
                obtain ⟨x, h3, h4⟩ := hM _ hat
                obtain ⟨u, h5, h6, h7⟩ := der_of_yield h3
                refine ⟨u, fun _ => ⟨h5, h6, ?_⟩⟩
                have h8 : (down vs r j ys).length = u.length + 1 := by
                  rw [down_length hr hj]; exact congrArg (· + 1) h5.length.symm
                have h9 := total_trace h8
                have h10 : x = (trace (down vs r j ys) u).2 := by
                  rw [h7, trace_tr h8, typ_len h6]; rfl
                rw [← h9, ← h10]; exact h4
              · exact ⟨ys j, fun _ => ⟨kids j hj, rfl, by rw [total_zero.mpr hnz]; exact Nat.zero_le _⟩⟩
            · exact ⟨[], fun h => (hj h).elim⟩
          choose zs hz using hkid
          have hσV : σ ∈ VM G s := by
            have : ∀ n, Rch G s n ⊆ VM G s := by
              intro n
              induction n with
              | zero => exact fun σ h => h.1
              | succ n ih => rintro σ (h | h); exacts [ih h, h.1]
            exact this n hσ
          obtain ⟨ws, w1, w2, w3⟩ := ih (lv σ) (by omega) σ hσV rfl
          have hty : ∀ j < r.rank, ty s (ys j) = ty s (zs j) := fun j hj => (hz j hj).2.1.symm
          have hlen : ∀ j < r.rank, (ys j).length = G.fan (r.child j) := fun j hj => (kids j hj).length
          have hgp : gaps vs (G.fan σ.1) = gaps ws (G.fan σ.1) := by
            rw [w2, ← e1]
            have : (r.eval ys).length = G.fan σ.1 := by simp [Rule.eval, G.rows _ _ hr]
            simp only [symAt, this]
          have hτ1 : r.child i = τ.1 := by rw [← e2]; rfl
          refine ⟨down ws r i zs, hτ1 ▸ .step w1 hr hi zs fun j hj _ => (hz j hj).1, ?_, ?_⟩
          · have h7 := down_gaps_words hr hgp hlen hi
            rw [hlen i hi] at h7
            rw [← hτ1, ← down_gaps hr hty, ← h7, ← e2]
            simp only [symAt, hlen i hi]
          · rw [total_down hr hi w1.length fun j hj _ => ((hz j hj).1).length]
            have hs : ∑ j ∈ (range r.rank).erase i, total (zs j) ≤ (r.rank - 1) * M := by
              have := Finset.sum_le_card_nsmul ((range r.rank).erase i) (fun j => total (zs j)) M
                fun j hj => (hz j (mem_range.mp (mem_of_mem_erase hj))).2.2
              simpa [card_erase_of_mem (mem_range.mpr hi)] using this
            have hcard : (upto (lv σ)).card + 1 ≤ (upto (n+1)).card := by
              refine Finset.card_lt_card ?_
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ρ hρ => ?_, fun h => ?_⟩
              · rw [mem_filter] at hρ ⊢; exact ⟨hρ.1, by omega⟩
              · have : τ ∈ upto (n+1) := by simp [upto, hτ, hn]
                rw [← h, mem_filter] at this; omega
            have h5 := hTT _ _ hr
            have h6 := Nat.mul_le_mul_right T hcard
            rw [Nat.add_mul, Nat.one_mul] at h6
            omega
  intro σ hσ
  obtain ⟨vs, h1, h2, h3⟩ := key _ σ hσ rfl
  exact ⟨vs, h1, h2, h3.trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))⟩

end P13.Printed
