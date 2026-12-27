import P13.GeneralNames

/-! Lemma 3.3(a) and Proposition 3.5 for arbitrary MCFGs. The derivations of the
tuple operator are written for lists of nonempty words. -/
namespace P13.General

open Finset

variable {A N T : Type*} [Monoid T] {τ : Typing A T} {L : Set (List A)} {G : Grammar A N}

/-- A good template for children 0,…,R-1 with n i components. -/
structure Tpl (R : ℕ) (n : ℕ → ℕ) (ρ : List (List (Sym A))) : Prop where
  bnd : ∀ p ∈ vars ρ.flatten, p.1 < R
  ord : ∀ i < R, (vars ρ.flatten).filter (fun p => decide (p.1 = i)) =
    (List.range (n i)).map fun j => (i, j)
  rows : ∀ row ∈ ρ, row ≠ [] ∧ Sep row

theorem Tpl.index {R : ℕ} {n : ℕ → ℕ} {ρ : List (List (Sym A))} (h : Tpl R n ρ) {p : ℕ × ℕ}
    (hp : p ∈ vars ρ.flatten) : p.1 < R ∧ p.2 < n p.1 := by
  have h1 := h.bnd p hp
  refine ⟨h1, ?_⟩
  have : p ∈ (vars ρ.flatten).filter (fun q => decide (q.1 = p.1)) := by simp [hp]
  rw [h.ord _ h1] at this
  obtain ⟨j, hj, he⟩ := List.mem_map.mp this
  rw [← he]; exact List.mem_range.mp hj

theorem mem_vars_flatten {ρ : List (List (Sym A))} {row : List (Sym A)} (h : row ∈ ρ) {p : ℕ × ℕ}
    (hp : p ∈ vars row) : p ∈ vars ρ.flatten := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem h
  rw [hab]; simp [vars_append, hp]

theorem rows_congr {ρ : List (List (Sym A))} {ξ ξ' : ℕ → Tup A}
    (h : ∀ p ∈ vars ρ.flatten, ξ p.1 = ξ' p.1) : ρ.map (spell ξ) = ρ.map (spell ξ') :=
  List.map_congr_left fun _ hrow => spell_congr fun p hp => h p (mem_vars_flatten hrow hp)

theorem fill_child {R : ℕ} {n : ℕ → ℕ} {ρ : List (List (Sym A))} (h : Tpl R n ρ) {i : ℕ} (hi : i < R)
    {D y : Tup A} (hD : D.length = ρ.length + 1) (hy : y.length = n i) (ζ : ℕ → Tup A) :
    fill (cut i (Function.update ζ R D) (join R 0 ρ)) y =
      fill D (ρ.map (spell (Function.update ζ i y))) ∧
    (cut i (Function.update ζ R D) (join R 0 ρ)).length = y.length + 1 := by
  have h1 := fill_cut i (Function.update ζ R D) y (join R 0 ρ)
  rw [filter_join (by omega), h.ord i hi, List.map_map, ← hy] at h1
  have e : (List.range y.length).map ((fun p : ℕ × ℕ => comp y p.2) ∘ fun j => (i, j)) = y :=
    comp_range y
  rw [e] at h1
  refine ⟨?_, by rw [cut_length, filter_join (by omega), h.ord i hi, hy]; simp⟩
  have e1 : Function.update (Function.update ζ R D) i y R = D := by
    rw [Function.update_of_ne (by omega), Function.update_self]
  rw [h1, spell_join _ _ _ _ (by rw [e1, hD]; omega), e1, List.drop_zero]
  congr 1
  refine rows_congr fun p hp => ?_
  have := h.bnd p hp
  by_cases hpi : p.1 = i
  · rw [hpi]; simp
  · rw [Function.update_of_ne hpi, Function.update_of_ne (by omega), Function.update_of_ne hpi]

/-! ### The inner words of a child context are nonempty -/

/-- The first word is nonempty. -/
def HeadNE (C : Tup A) : Prop := ∃ h t, C = h :: t ∧ h ≠ []

def AdjOK (i : ℕ) (ζ : ℕ → Tup A) : List (Sym A) → Prop
  | [] => True
  | Sum.inl _ :: l => AdjOK i ζ l
  | Sum.inr p :: l => (p.1 = i → (∀ q ∈ vars l, q.1 ≠ i) ∨ HeadNE (cut i ζ l)) ∧ AdjOK i ζ l

theorem tail_pre (w : List A) (C : Tup A) (h : C ≠ []) : (pre w C).tail = C.tail := by
  cases C with
  | nil => exact (h rfl).elim
  | cons c C => rfl

theorem cut_inner (i : ℕ) (ζ : ℕ → Tup A) : ∀ l : List (Sym A), AdjOK i ζ l → Inner (cut i ζ l)
  | [], _ => by intro x hx; simp [cut] at hx
  | Sum.inl a :: l, h => by
    have := cut_inner i ζ l h
    simp only [Inner, cut, tail_pre _ _ (cut_ne_nil i ζ l)] at this ⊢
    exact this
  | Sum.inr p :: l, h => by
    have ih := cut_inner i ζ l h.2
    by_cases hp : p.1 = i
    · simp only [Inner, cut, hp, if_true, List.tail_cons]
      obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ l)
      rcases eq_or_ne C [] with hC0 | hC0
      · rw [hC, hC0]; simp
      have hc : c ≠ [] := by
        rcases h.1 hp with h1 | ⟨c', C', h1, h2⟩
        · have := cut_length i ζ l
          rw [List.filter_eq_nil_iff.mpr (by intro q hq; simpa using h1 q hq), hC] at this
          exact (hC0 (by simpa using this)).elim
        · rw [hC] at h1; rw [(List.cons.inj h1).1]; exact h2
      rw [hC] at ih ⊢
      rw [List.dropLast_cons_of_ne_nil hC0]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact ih x hx
    · simp only [Inner, cut, hp, if_false, tail_pre _ _ (cut_ne_nil i ζ l)] at ih ⊢
      exact ih

theorem headNE_pre {w : List A} (hw : w ≠ []) {C : Tup A} (hC : C ≠ []) : HeadNE (pre w C) := by
  obtain ⟨c, C, rfl⟩ := List.exists_cons_of_ne_nil hC
  exact ⟨w ++ c, C, rfl, by simp [hw]⟩

theorem adj_row {i : ℕ} {ζ : ℕ → Tup A} {m : List (Sym A)} (hm : AdjOK i ζ m)
    (hm' : (∀ q ∈ vars m, q.1 ≠ i) ∨ HeadNE (cut i ζ m)) : ∀ row : List (Sym A), Sep row →
    (∀ p ∈ vars row, p.1 ≠ i → comp (ζ p.1) p.2 ≠ []) → AdjOK i ζ (row ++ m)
  | [], _, _ => hm
  | Sum.inl a :: row, h, hv => adj_row hm hm' row h.tail hv
  | Sum.inr p :: row, h, hv => by
    have ih := adj_row hm hm' row h.tail fun q hq => hv q (by simp [vars, hq])
    refine ⟨fun hp => ?_, ih⟩
    rcases row with _ | ⟨y, row⟩
    · exact hm'
    · right
      rcases y with b | q
      · exact headNE_pre (List.cons_ne_nil b []) (cut_ne_nil i ζ _)
      · have hq : q.1 ≠ i := by
          intro hq
          have := (List.chain'_cons.mp h).1 p.1 p.2 q.2 rfl
          exact this (by rw [hp, ← hq])
        have e : cut i ζ (Sum.inr q :: row ++ m) = pre (comp (ζ q.1) q.2) (cut i ζ (row ++ m)) := by
          simp [cut, hq]
        change HeadNE (cut i ζ (Sum.inr q :: row ++ m))
        rw [e]
        exact headNE_pre (hv q (by simp [vars]) hq) (cut_ne_nil i ζ _)

theorem adj_join {R i : ℕ} (hi : i ≠ R) {ζ : ℕ → Tup A} (rows : List (List (Sym A))) : ∀ g,
    (ζ R).length = g + rows.length + 1 → (∀ j, g < j → j + 1 < (ζ R).length → comp (ζ R) j ≠ []) →
    (∀ row ∈ rows, Sep row) → (∀ p ∈ vars rows.flatten, p.1 ≠ i → comp (ζ p.1) p.2 ≠ []) →
    AdjOK i ζ (join R g rows) := by
  induction rows with
  | nil => intro g _ _ _ _; exact ⟨fun h => (hi h.symm).elim, trivial⟩
  | cons row rows ih =>
    intro g hl hg hs hv
    simp only [List.flatten_cons, vars_append, List.mem_append] at hv
    simp only [List.length_cons] at hl
    refine ⟨fun h => (hi h.symm).elim, ?_⟩
    refine adj_row (ih (g+1) (by omega) (fun j h1 h2 => hg j (by omega) h2)
      (fun r hr => hs r (by simp [hr])) fun p hp => hv p (Or.inr hp)) ?_ row (hs row (by simp))
      fun p hp => hv p (Or.inl hp)
    cases rows with
    | nil => left; intro q hq; simp [join, vars] at hq; rw [hq]; exact hi.symm
    | cons r rs =>
      right
      have e : cut i ζ (join R (g+1) (r :: rs)) = pre (comp (ζ R) (g+1))
          (cut i ζ (r ++ join R (g+1+1) rs)) := by simp [join, cut, hi.symm]
      rw [e]
      exact headNE_pre (hg (g+1) (by omega) (by simp at hl; omega)) (cut_ne_nil i ζ _)

theorem inner_comp {D : Tup A} (h : Inner D) {j : ℕ} (h0 : 0 < j) (h1 : j + 1 < D.length) :
    comp D j ≠ [] := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  have hl : j < D.tail.dropLast.length := by simp; omega
  have : D.tail.dropLast[j] = comp D (j+1) := by
    simp [comp, List.getElem?_eq_getElem (show j+1 < D.length by omega)]
  rw [← this]; exact h _ (List.getElem_mem _)

theorem comp_ne {x : Tup A} (h : ∀ u ∈ x, u ≠ []) {j : ℕ} (hj : j < x.length) : comp x j ≠ [] := by
  have : comp x j = x[j] := by simp [comp, List.getElem?_eq_getElem hj]
  rw [this]; exact h _ (List.getElem_mem _)

theorem comp_typ {x y : Tup A} (h : typ τ x = typ τ y) (j : ℕ) :
    τ.ty (comp x j) = τ.ty (comp y j) := by
  have := congrArg (fun l => l[j]?) h
  simp only [typ, List.getElem?_map] at this
  simp only [comp]
  cases hx : x[j]? <;> cases hy : y[j]? <;> simp_all

theorem spell_typ {ξ ξ' : ℕ → Tup A} (l : List (Sym A)) (h : ∀ p ∈ vars l,
    τ.ty (comp (ξ p.1) p.2) = τ.ty (comp (ξ' p.1) p.2)) :
    τ.ty (spell ξ l) = τ.ty (spell ξ' l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with a | p
    · have e : ∀ ξ : ℕ → Tup A, spell ξ (Sum.inl a :: l) = [a] ++ spell ξ l := fun _ => rfl
      rw [e, e, τ.app, τ.app, ih h]
    · simp only [spell, τ.app]
      rw [h p (by simp [vars]), ih fun q hq => h q (by simp [vars, hq])]

theorem rows_typ {ρ : List (List (Sym A))} {ξ ξ' : ℕ → Tup A} (h : ∀ p ∈ vars ρ.flatten,
    typ τ (ξ p.1) = typ τ (ξ' p.1)) : typ τ (ρ.map (spell ξ)) = typ τ (ρ.map (spell ξ')) := by
  simp only [typ, List.map_map]
  exact List.map_congr_left fun row hrow => spell_typ row fun p hp =>
    comp_typ (h p (mem_vars_flatten hrow hp)) p.2

theorem spell_ne {ξ : ℕ → Tup A} {l : List (Sym A)} (hl : l ≠ [])
    (h : ∀ p ∈ vars l, comp (ξ p.1) p.2 ≠ []) : spell ξ l ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l => rcases a with a | p
                · simp [spell]
                · simp [spell, h p (by simp [vars])]

/-- Lemma 3.3(a). -/
theorem template_equiv {R : ℕ} {n : ℕ → ℕ} {ρ : List (List (Sym A))} (h : Tpl R n ρ)
    {xs zs : ℕ → Tup A} (hn : ∀ i < R, (xs i).length = n i) (hx : ∀ i < R, ∀ u ∈ xs i, u ≠ [])
    (hz : ∀ i < R, ∀ u ∈ zs i, u ≠ []) (hT : ∀ i < R, TEq τ L (xs i) (zs i)) :
    TEq τ L (ρ.map (spell xs)) (ρ.map (spell zs)) := by
  refine ⟨rows_typ fun p hp => (hT _ (h.bnd p hp)).1, fun D hD hi => ?_⟩
  rw [List.length_map] at hD
  let ζ : ℕ → ℕ → Tup A := fun k i => if i < k then zs i else xs i
  have hzn : ∀ i < R, (zs i).length = n i := fun i hi => by rw [← hn i hi, typ_len (hT i hi).1]
  have hstep : ∀ k ≤ R, (fill D (ρ.map (spell xs)) ∈ L ↔ fill D (ρ.map (spell (ζ k))) ∈ L) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : ζ 0 = xs := by funext i; simp [ζ]
      rw [this]
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have hk : k < R := hk
      have e1 : Function.update (ζ k) k (xs k) = ζ k := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [ζ]
        · rw [Function.update_of_ne hik]
      have e2 : Function.update (ζ k) k (zs k) = ζ (k+1) := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [ζ]
        · rw [Function.update_of_ne hik]
          simp only [ζ, show (i < k+1) = (i < k) by simp; omega]
      have f1 := fill_child h hk hD (hn k hk) (ζ k)
      have f2 := fill_child h hk hD (hzn k hk) (ζ k)
      rw [e1] at f1
      rw [e2] at f2
      rw [← f1.1, ← f2.1]
      refine (hT k hk).2 _ f1.2 (cut_inner _ _ _ (adj_join (by omega) ρ 0 ?_ ?_ ?_ ?_))
      · rw [Function.update_self, hD]; omega
      · intro j h1 h2
        rw [Function.update_self] at h2 ⊢
        exact inner_comp hi h1 h2
      · exact fun row hr => (h.rows row hr).2
      · intro p hp _
        obtain ⟨h1, h2⟩ := h.index hp
        rw [Function.update_of_ne (by omega)]
        by_cases hpk : p.1 < k
        · simp only [ζ, hpk, if_true]
          exact comp_ne (hz _ h1) (by rw [hzn _ h1]; exact h2)
        · simp only [ζ, hpk, if_false]
          exact comp_ne (hx _ h1) (by rw [hn _ h1]; exact h2)
  have : ρ.map (spell (ζ R)) = ρ.map (spell zs) :=
    rows_congr fun p hp => by simp [ζ, h.bnd p hp]
  rw [← this]; exact hstep R le_rfl

/-! ### Derivations of the operator -/

def Pos (x : Tup A) : Prop := ∀ u ∈ x, u ≠ []

/-- The rules (U) and (D) of Definition 3.1 on tuples of nonempty words. Children
with no component are left out. -/
inductive MD (τ : Typing A T) (K : Set (List A)) (f r : ℕ) : Tup A → Tup A → Prop
  | link {x z o D : Tup A} (ht : typ τ x = typ τ z) (hx : Pos x) (hz : Pos z)
      (hD : D.length = x.length + 1) (hi : Inner D) (h1 : fill D x ∈ K) (h2 : fill D z ∈ K)
      (h : MD τ K f r z o) : MD τ K f r x o
  | dec {R : ℕ} {ρ : List (List (Sym A))} {xs vs : ℕ → Tup A} {D : Tup A} (hR : R ≤ r)
      (hρ : Tpl R (fun i => (xs i).length) ρ) (hne : ρ ≠ []) (hρf : ρ.length ≤ f)
      (hl : ∀ i < R, (vs i).length = (xs i).length) (hx : ∀ i < R, Pos (xs i))
      (hv : ∀ i < R, Pos (vs i)) (hf : ∀ i < R, (xs i).length ≤ f)
      (hD : D.length = ρ.length + 1) (hi : Inner D) (h1 : fill D (ρ.map (spell xs)) ∈ K)
      (kids : ∀ i < R, xs i ≠ [] → MD τ K f r (xs i) (vs i)) :
      MD τ K f r (ρ.map (spell xs)) (ρ.map (spell vs))

/-! ### Annotated rules -/

/-- An annotated rule X → ρ(Y₁,…,Y_k): a rule with the sorts of its head and its
children. A child with empty yield is recorded without a type. -/
abbrev Key (A N T : Type*) := (N × Rule A N) × Sort' N T × List (Sort' N T)

/-- A node of a sentence tree with this annotated rule. -/
structure RNode (G : Grammar A N) (τ : Typing A T) (κ : Key A N T) (vs : Tup A) (ys : ℕ → Tup A) :
    Prop where
  ctx : Ctx G κ.1.1 vs
  rule : κ.1 ∈ G.rules
  kids : ∀ i < κ.1.2.rank, Der G (κ.1.2.child i) (ys i)
  head : sortOf τ κ.1.1 vs (κ.1.2.eval ys) = κ.2.1
  sorts : (List.range κ.1.2.rank).map
    (fun i => sortOf τ (κ.1.2.child i) (down vs κ.1.2 i ys) (ys i)) = κ.2.2
  ne : (trace vs (κ.1.2.eval ys)).2 ≠ []

theorem cut_mask (i : ℕ) {ζ ζ' : ℕ → Tup A} : ∀ {l : List (Sym A)}, SameMask l ζ ζ' →
    mask (cut i ζ l) = mask (cut i ζ' l)
  | [], _ => rfl
  | Sum.inl a :: l, h => by
    have ih := cut_mask i (l := l) h
    obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ l)
    obtain ⟨c', C', hC'⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ' l)
    simp only [cut, hC, hC', pre, mask, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨rfl, ih.2⟩
  | Sum.inr p :: l, h => by
    have ih := cut_mask i (l := l) fun q hq => h q (by simp [vars, hq])
    have hp := h p (by simp [vars])
    by_cases hpi : p.1 = i
    · simp only [cut, hpi, if_true, mask, List.map_cons, List.cons.injEq, true_and]
      exact ih
    · obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ l)
      obtain ⟨c', C', hC'⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ' l)
      simp only [cut, hpi, if_false, hC, hC', pre, mask, List.map_cons, List.cons.injEq] at ih ⊢
      refine ⟨?_, ih.2⟩
      have he : ∀ u v : List A, (u ++ v).isEmpty = (u.isEmpty && v.isEmpty) := by
        intro u v; cases u <;> rfl
      rw [he, he, hp, ih.1]

theorem mask_comp {x y : Tup A} (h : mask x = mask y) (j : ℕ) :
    (comp x j).isEmpty = (comp y j).isEmpty := by
  have := congrArg (fun l => l[j]?) h
  simp only [mask, List.getElem?_map] at this
  simp only [comp]
  cases hx : x[j]? <;> cases hy : y[j]? <;> simp_all

theorem vars_join {R : ℕ} (rows : List (List (Sym A))) : ∀ g, ∀ p ∈ vars (join R g rows),
    p.1 = R ∨ p ∈ vars rows.flatten := by
  induction rows with
  | nil => intro g p hp; simp [join, vars] at hp; left; rw [hp]
  | cons row rows ih =>
    intro g p hp
    simp only [join, vars, vars_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact Or.inl rfl
    · right; simp [vars_append, hp]
    · exact (ih _ p hp).imp_right fun h => by simp [vars_append, h]

theorem letters_join (R : ℕ) (rows : List (List (Sym A))) : ∀ g,
    letters (join R g rows) = letters rows.flatten := by
  induction rows with
  | nil => intro g; rfl
  | cons row rows ih => intro g; simp [join, letters, letters_append, ih]

theorem scanC_absent {i : ℕ} (ζ : ℕ → Tup A) : ∀ {l : List (Sym A)}, (∀ p ∈ vars l, p.1 ≠ i) →
    (scanC i ζ l).2 = []
  | [], _ => rfl
  | Sum.inl a :: l, h => scanC_absent (l := l) ζ h
  | Sum.inr p :: l, h => by
    simp only [scanC, h p (by simp [vars]), if_false]
    exact scanC_absent (l := l) ζ fun q hq => h q (by simp [vars, hq])

/-- The traces at a node and at its children fit the template. -/
theorem trace_child {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {i : ℕ} (hi : i < r.rank)
    (vs : Tup A) {ys : ℕ → Tup A} (hy : (ys i).length = G.fan (r.child i)) :
    trace (down vs r i ys) (ys i) =
      scanC i (Function.update ys r.rank vs) (join r.rank 0 r.body) := by
  have h := trace_cut i (Function.update ys r.rank vs) (join r.rank 0 r.body)
  rw [filter_join (by omega), G.ordered _ _ hr i hi, List.map_map, ← hy] at h
  rw [← h]
  have e : (List.range (ys i).length).map ((fun p : ℕ × ℕ =>
      comp (Function.update ys r.rank vs p.1) p.2) ∘ fun j => (i, j)) = ys i := by
    refine Eq.trans (List.map_congr_left fun j _ => ?_) (comp_range (ys i))
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (by omega)]
  rw [e]; rfl

theorem trace_head {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) (ys : ℕ → Tup A) :
    trace vs (r.eval ys) =
      scanP r.rank (Function.update ys r.rank vs) (join r.rank 0 r.body) := by
  have h := trace_join r.rank (Function.update ys r.rank vs) r.body 0
    (by rw [Function.update_self, hv, G.rows _ _ hr]; omega)
    fun p hp => (G.bound _ _ hr p hp).ne
  rw [Function.update_self, List.drop_zero] at h
  rw [← h]
  congr 1
  exact rows_congr fun p hp => by rw [Function.update_of_ne (G.bound _ _ hr p hp).ne]

theorem RNode.kid_sort {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys)
    {i : ℕ} (hi : i < κ.1.2.rank) : (κ.2.2[i]?).getD (κ.1.1, [], [], []) =
      sortOf τ (κ.1.2.child i) (down vs κ.1.2 i ys) (ys i) := by
  rw [← h.sorts]; simp [hi]

/-- What the template of an annotated rule satisfies at each of its nodes. -/
structure Annot (κ : Key A N T) (ρ : List (List (Sym A))) (vs : Tup A) (ys : ℕ → Tup A) : Prop where
  val : (trace vs (κ.1.2.eval ys)).2 =
    ρ.map (spell fun i => (trace (down vs κ.1.2 i ys) (ys i)).2)
  tpl : Tpl κ.1.2.rank (fun i => (trace (down vs κ.1.2 i ys) (ys i)).2.length) ρ
  lets : letters ρ.flatten = letters κ.1.2.body.flatten

omit [Monoid T] in
theorem annot_of_fit {κ : Key A N T} {ρ : List (List (Sym A))} {vs : Tup A} {ys : ℕ → Tup A}
    (hr : κ.1 ∈ G.rules) (hv : vs.length = G.fan κ.1.1 + 1)
    (hk : ∀ i < κ.1.2.rank, Der G (κ.1.2.child i) (ys i))
    (h : Fit κ.1.2.rank (Function.update ys κ.1.2.rank vs) (join κ.1.2.rank 0 κ.1.2.body) ρ) :
    Annot κ ρ vs ys := by
  have hr : (κ.1.1, κ.1.2) ∈ G.rules := hr
  have hb : ∀ p ∈ vars ρ.flatten, p.1 < κ.1.2.rank := by
    intro p hp
    by_contra hc
    have h0 := h.own p hp
    have h1 : p ∈ (vars ρ.flatten).filter (fun q => decide (q.1 = p.1)) := by simp [hp]
    rw [h.ord p.1 h0, scanC_absent] at h1
    · simp at h1
    · intro q hq hqp
      rcases vars_join _ _ q hq with h2 | h2
      · omega
      · have := G.bound _ _ hr q h2
        omega
  refine ⟨?_, ⟨hb, fun i hi => ?_, h.rows⟩, by rw [h.lets, letters_join]⟩
  · rw [trace_head hr hv ys, ← h.val]
    refine rows_congr fun p hp => ?_
    rw [trace_child hr (hb p hp) vs (hk _ (hb p hp)).length]
  · rw [h.ord i (by omega), trace_child hr hi vs (hk i hi).length]

open Classical in
/-- The template of an annotated rule. -/
noncomputable def tpl (G : Grammar A N) (τ : Typing A T) (κ : Key A N T) : List (List (Sym A)) :=
  if h : ∃ (vs : Tup A) (ys : ℕ → Tup A), RNode G τ κ vs ys then
    (exists_template κ.1.2.rank (Function.update h.choose_spec.choose κ.1.2.rank h.choose)
      (join κ.1.2.rank 0 κ.1.2.body)).choose
  else []

/-- One template serves all nodes with the same annotated rule. -/
theorem tpl_annot {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys) :
    Annot κ (tpl G τ κ) vs ys := by
  have hex : ∃ (vs : Tup A) (ys : ℕ → Tup A), RNode G τ κ vs ys := ⟨vs, ys, h⟩
  have hr : (κ.1.1, κ.1.2) ∈ G.rules := h.rule
  rw [tpl, dif_pos hex]
  have hspec := (exists_template κ.1.2.rank (Function.update hex.choose_spec.choose κ.1.2.rank
    hex.choose) (join κ.1.2.rank 0 κ.1.2.body)).choose_spec
  have h₀ := hex.choose_spec.choose_spec
  generalize (exists_template κ.1.2.rank (Function.update hex.choose_spec.choose κ.1.2.rank
    hex.choose) (join κ.1.2.rank 0 κ.1.2.body)).choose = ρ at hspec ⊢
  generalize hex.choose_spec.choose = zs at h₀ hspec
  generalize hex.choose = ws at h₀ hspec
  have hmk : ∀ i < κ.1.2.rank, mask (zs i) = mask (ys i) := by
    intro i hi
    have := (h₀.kid_sort hi).symm.trans (h.kid_sort hi)
    simp only [sortOf, Prod.mk.injEq, true_and] at this
    exact this.1
  -- the words around of the chosen node with the children of the given one
  have hA := annot_of_fit (κ := κ) (vs := ws) (ys := ys) h.rule h₀.ctx.length h.kids (hspec _ (by
    intro p hp
    by_cases hpR : p.1 = κ.1.2.rank
    · rw [hpR, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hpR, Function.update_of_ne hpR]
      exact mask_comp (hmk _ (G.bound _ _ hr p ((vars_join _ _ p hp).resolve_left hpR))) _))
  have hj : joins ws (κ.1.2.eval ys) = joins vs (κ.1.2.eval ys) := by
    have e := h₀.head.trans h.head.symm
    simp only [sortOf, Prod.mk.injEq, true_and] at e
    rw [← e.2.1, joins_mask ws e.1]
  have hl : ws.length = vs.length := by rw [h₀.ctx.length, h.ctx.length]
  have hkid : ∀ i < κ.1.2.rank, (trace (down ws κ.1.2 i ys) (ys i)).2 =
      (trace (down vs κ.1.2 i ys) (ys i)).2 := by
    intro i hi
    rw [trace_child hr hi ws (h.kids i hi).length, trace_child hr hi vs (h.kids i hi).length]
    refine scanC_agree (R := κ.1.2.rank) (by omega) (fun j hj => by
      rw [Function.update_of_ne hj, Function.update_of_ne hj]) _ ?_
    have hrow : ∀ us : Tup A, κ.1.2.body.map (spell (Function.update ys κ.1.2.rank us)) =
        κ.1.2.eval ys := fun us =>
      rows_congr fun p hp => by rw [Function.update_of_ne (G.bound _ _ hr p hp).ne]
    refine agree_join (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
      κ.1.2.body 0 ?_ ?_ (fun p hp => (G.bound _ _ hr p hp).ne) ?_
    · rw [Function.update_self, h₀.ctx.length, G.rows _ _ hr]; omega
    · rw [Function.update_self, h.ctx.length, G.rows _ _ hr]; omega
    · rw [hrow, Function.update_self, Function.update_self, List.drop_zero, List.drop_zero]
      exact hj
  refine ⟨?_, ⟨hA.tpl.bnd, fun i hi => by rw [hA.tpl.ord i hi, hkid i hi], hA.tpl.rows⟩, hA.lets⟩
  rw [← trace_joins hl hj, hA.val]
  exact rows_congr fun p hp => hkid _ (hA.tpl.bnd p hp)

/-! ### Proposition 3.5 -/

/-- A choice of names and contexts, one for each sort. A child with empty yield has the
empty tuple. -/
structure Names (G : Grammar A N) (τ : Typing A T) (ℓ : ℕ) where
  nx : Sort' N T → Tup A
  nD : Sort' N T → Tup A
  ok : ∀ σ vs y, Node G τ σ vs y → Name G τ σ ℓ (nx σ) (nD σ)
  nil : ∀ σ, σ.2.2.2 = [] → nx σ = []

variable {ℓ : ℕ} (P : Names G τ ℓ)

/-- The first words of (6). -/
def nameWord (σ : Sort' N T) : List A := fill (P.nD σ) (P.nx σ)

/-- The sort of child i. -/
def kidSort (κ : Key A N T) (i : ℕ) : Sort' N T := (κ.2.2[i]?).getD (κ.1.1, [], [], [])

noncomputable def ruleTuple (κ : Key A N T) : Tup A :=
  (tpl G τ κ).map (spell fun i => P.nx (kidSort κ i))

/-- The second words of (6). -/
noncomputable def ruleWord (κ : Key A N T) : List A := fill (P.nD κ.2.1) (ruleTuple P κ)

variable {P}

theorem node_of_der {X : N} {vs y : Tup A} (hv : Ctx G X vs) (hy : Der G X y)
    (hne : (trace vs y).2 ≠ []) : Node G τ (sortOf τ X vs y) vs y := ⟨hv, hy, rfl, hne⟩

theorem RNode.kid_equiv {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys)
    {i : ℕ} (hi : i < κ.1.2.rank) :
    TEq τ (lang G) (P.nx (kidSort κ i)) (trace (down vs κ.1.2 i ys) (ys i)).2 ∧
      Pos (P.nx (kidSort κ i)) ∧ total (P.nx (kidSort κ i)) ≤ ℓ := by
  have hs : kidSort κ i = sortOf τ (κ.1.2.child i) (down vs κ.1.2 i ys) (ys i) := h.kid_sort hi
  by_cases h0 : (trace (down vs κ.1.2 i ys) (ys i)).2 = []
  · have : P.nx (kidSort κ i) = [] := P.nil _ (by rw [hs]; simp [sortOf, h0, typ])
    rw [this, h0]
    exact ⟨TEq.refl _, by intro u hu; simp at hu, by simp [total]⟩
  · have hn : Node G τ (kidSort κ i) (down vs κ.1.2 i ys) (ys i) := by
      rw [hs]
      exact node_of_der (.step h.ctx h.rule hi ys fun j hj _ => h.kids j hj) (h.kids i hi) h0
    have := P.ok _ _ _ hn
    exact ⟨this.equiv _ _ hn, this.pos, this.short⟩

theorem RNode.head_node {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys) :
    Node G τ κ.2.1 vs (κ.1.2.eval ys) := by
  rw [← h.head]
  exact node_of_der h.ctx (.node h.rule ys h.kids) h.ne

theorem ruleTuple_equiv {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys) :
    TEq τ (lang G) (ruleTuple P κ) (trace vs (κ.1.2.eval ys)).2 := by
  have hA := tpl_annot h
  rw [hA.val]
  exact template_equiv hA.tpl (fun i hi => typ_len (h.kid_equiv hi).1.1)
    (fun i hi => (h.kid_equiv (P := P) hi).2.1) (fun i _ => (trace_wf _ _).ne)
    fun i hi => (h.kid_equiv hi).1

theorem name_rule_equiv {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys) :
    TEq τ (lang G) (P.nx κ.2.1) (ruleTuple P κ) :=
  ((P.ok _ _ _ h.head_node).equiv _ _ h.head_node).trans (ruleTuple_equiv h).symm

/-- The words (6) belong to the target. -/
theorem nameWord_mem {σ : Sort' N T} {vs y : Tup A} (h : Node G τ σ vs y) :
    nameWord P σ ∈ lang G := (P.ok _ _ _ h).acc

theorem ruleWord_mem {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys) :
    ruleWord P κ ∈ lang G := by
  have hn := P.ok _ _ _ h.head_node
  exact ((name_rule_equiv h).2 _ hn.len hn.inner).mp hn.acc

theorem nameWord_length {σ : Sort' N T} {vs y : Tup A} (h : Node G τ σ vs y) :
    (nameWord P σ).length ≤ 2*ℓ := by
  have hn := P.ok _ _ _ h
  rw [nameWord, length_fill hn.len]
  have := hn.short
  have := hn.short'
  omega

theorem ruleWord_length {κ : Key A N T} {vs : Tup A} {ys : ℕ → Tup A} (h : RNode G τ κ vs ys)
    {t r : ℕ} (ht : letters κ.1.2.body.flatten ≤ t) (hr : κ.1.2.rank ≤ r) :
    (ruleWord P κ).length ≤ t + (1+r)*ℓ := by
  have hn := P.ok _ _ _ h.head_node
  have he := (name_rule_equiv (P := P) h).1
  have hA := tpl_annot h
  rw [ruleWord, length_fill (by rw [hn.len, typ_len he]), ruleTuple, total_rows,
    hA.lets, sum_by_child _ κ.1.2.rank _ hA.tpl.bnd]
  have hs : ∑ i ∈ range κ.1.2.rank, (((vars (tpl G τ κ).flatten).filter
      (fun p => decide (p.1 = i))).map fun p =>
        (comp (P.nx (kidSort κ p.1)) p.2).length).sum ≤ ∑ _i ∈ range κ.1.2.rank, ℓ := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := mem_range.mp hi
    obtain ⟨k1, _, k3⟩ := h.kid_equiv (P := P) hi
    rw [hA.tpl.ord i hi, List.map_map, ← typ_len k1.1]
    exact le_trans (le_of_eq (total_eq_sum (P.nx (kidSort κ i)))) k3
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hs
  have := hn.short'
  have := Nat.mul_le_mul_right ℓ hr
  have e : (1+r)*ℓ = ℓ + r*ℓ := by ring
  omega

/-- Proposition 3.5: the names derive the traces. -/
theorem names_derive {f : ℕ} (hF : ∀ X, G.fan X ≤ f) {r : ℕ}
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) {K : Set (List A)}
    (hN : ∀ σ vs y, Node G τ σ vs y → nameWord P σ ∈ K)
    (hR : ∀ κ vs ys, RNode G τ κ vs ys → ruleWord P κ ∈ K) {X : N} {y : Tup A} (hy : Der G X y) :
    ∀ vs, Ctx G X vs → (trace vs y).2 ≠ [] →
      MD τ K f r (P.nx (sortOf τ X vs y)) (trace vs y).2 := by
  induction hy with
  | @node X ρ hρ ys kids ih =>
    intro vs hv hne
    let κ : Key A N T := ((X, ρ), sortOf τ X vs (ρ.eval ys),
      (List.range ρ.rank).map fun i => sortOf τ (ρ.child i) (down vs ρ i ys) (ys i))
    have h : RNode G τ κ vs ys := ⟨hv, hρ, kids, rfl, rfl, hne⟩
    have hh := h.head_node
    have hn := P.ok _ _ _ hh
    have he := name_rule_equiv (P := P) h
    have hA := tpl_annot h
    have hk := fun i (hi : i < ρ.rank) => h.kid_equiv (P := P) hi
    have hrl : (tpl G τ κ).length = (P.nx κ.2.1).length := by
      rw [typ_len he.1]; simp [ruleTuple]
    have hrl' : (tpl G τ κ).length = (trace vs (ρ.eval ys)).2.length := by
      rw [hrl, typ_len (hn.equiv _ _ hh).1]
    refine .link he.1 hn.pos (ne_of_typ he.1 hn.pos) hn.len hn.inner (hN _ _ _ hh) (hR _ _ _ h) ?_
    rw [show (trace vs (ρ.eval ys)).2 = _ from hA.val]
    refine .dec (hr _ _ hρ) ⟨hA.tpl.bnd, fun i hi => by
        rw [hA.tpl.ord i hi, typ_len (hk i hi).1.1], hA.tpl.rows⟩ ?_ ?_
      (fun i hi => (typ_len (hk i hi).1.1).symm)
      (fun i hi => (hk i hi).2.1) (fun i _ => (trace_wf _ _).ne) ?_ (by rw [hn.len, hrl])
      hn.inner (hR _ _ _ h) ?_
    · intro h0
      rw [h0] at hrl'
      exact hne (List.length_eq_zero_iff.mp hrl'.symm)
    · rw [hrl']
      exact (trace_length_le _ _).trans (by rw [hh.der.length]; exact hF _)
    · intro i hi
      rw [typ_len (hk i hi).1.1]
      exact (trace_length_le _ _).trans (by rw [(kids i hi).length]; exact hF _)
    · intro i hi hxi
      have := ih i hi (down vs ρ i ys) (.step hv hρ hi ys fun j hj _ => kids j hj) (by
        intro h0
        apply hxi
        have := typ_len (hk i hi).1.1
        rw [h0] at this
        exact List.length_eq_zero_iff.mp this)
      rw [show kidSort κ i = _ from h.kid_sort hi]
      exact this

/-- Every nonempty word of the target is derived from the name of a sort of the start
symbol, and this name is a word of the data. -/
theorem names_generate {f : ℕ} (hF : ∀ X, G.fan X ≤ f) {r : ℕ}
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r) {K : Set (List A)}
    (hN : ∀ σ vs y, Node G τ σ vs y → nameWord P σ ∈ K)
    (hR : ∀ κ vs ys, RNode G τ κ vs ys → ruleWord P κ ∈ K) {w : List A} (hw : w ∈ lang G)
    (hw0 : w ≠ []) : ∃ x : List A, x ≠ [] ∧ x ∈ K ∧ MD τ K f r [x] [w] := by
  have hd : Der G G.start [w] := hw
  obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil hw0
  have ht : trace [[], []] [a :: w'] = ([[], []], [a :: w']) := by
    simp [trace, preC, add, pre]
  have hn : Node G τ (sortOf τ G.start [[], []] [a :: w']) [[], []] [a :: w'] :=
    node_of_der .root hd (by rw [ht]; simp)
  have hm := names_derive (P := P) (τ := τ) hF hr hN hR hd _ .root (by rw [ht]; simp)
  rw [ht] at hm
  have hP := P.ok _ _ _ hn
  have h1 := hP.equiv _ _ hn
  rw [ht] at h1
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (typ_len h1.1)
  refine ⟨x, hP.pos x (by rw [hx]; simp), ?_, by rw [← hx]; exact hm⟩
  have := hN _ _ _ hn
  rw [nameWord, hP.root rfl, hx] at this
  simpa [fill] using this

end P13.General
