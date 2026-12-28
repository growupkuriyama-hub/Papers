import P13.PrintedEdition

/-! The remaining claims on G^M in Section 3.2. The template of a rule in P^M depends only on
the rule of G, on J and on the types of the yields of the children. This bounds the number of rules
in P^M, so at a fixed rank cap the witness set itself has O(|G|) words, as in the proof of
Corollary 3.11. If all rules of G are good, the rules in P^M are the rules
A^t → ρ(B₁^{t₁},…,B_k^{t_k}) of the first definition. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General P13.Observation
open P13.TupleContext hiding fill

variable {A S N : Type*}

/-! ### The words before the first and after the last component do not matter -/

theorem join_mid (R : ℕ) (rows : List (List (Sym A))) : ∀ g, rows ≠ [] →
    ∃ L : List (Sym A), join R g rows = Sum.inr (R, g) :: (L ++ [Sum.inr (R, g + rows.length)]) ∧
      ∀ p ∈ vars L, (p.1 = R ∧ g < p.2 ∧ p.2 < g + rows.length) ∨ p ∈ vars rows.flatten := by
  induction rows with
  | nil => intro g h; exact (h rfl).elim
  | cons row rows ih =>
    intro g _
    rcases rows with _ | ⟨row', rows⟩
    · exact ⟨row, by simp [join], fun p hp => Or.inr (by simpa [vars_append] using hp)⟩
    · obtain ⟨L, h1, h2⟩ := ih (g+1) (List.cons_ne_nil _ _)
      refine ⟨row ++ Sum.inr (R, g+1) :: L, ?_, ?_⟩
      · rw [join, h1]
        simp only [List.length_cons, List.append_assoc, List.cons_append]
        rw [show g + 1 + (rows.length + 1) = g + (rows.length + 1 + 1) by omega]
      · intro p hp
        simp only [vars_append, vars, List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · right; simp [vars_append, hp]
        · left; simp
        · rcases h2 p hp with ⟨a, b, c⟩ | h
          · left; simp only [List.length_cons] at c ⊢; exact ⟨a, by omega, by omega⟩
          · right
            rw [List.flatten_cons, vars_append]; exact List.mem_append_right _ h

theorem headOn_last (R d : ℕ) (e : ℕ × ℕ → Bool) : ∀ l : List (Sym A),
    headOn R e (l ++ [Sum.inr (R, d)]) = headOn R e l
  | [] => by simp [headOn]
  | Sum.inl _ :: _ => rfl
  | Sum.inr p :: l => by simp only [List.cons_append, headOn, headOn_last R d e l]

theorem childOn_last {R i : ℕ} (hi : i ≠ R) (d : ℕ) (e : ℕ × ℕ → Bool) : ∀ l : List (Sym A),
    childOn i e (l ++ [Sum.inr (R, d)]) = childOn i e l
  | [] => by simp [childOn, hi.symm]
  | Sum.inl _ :: _ => rfl
  | Sum.inr p :: l => by simp only [List.cons_append, childOn, childOn_last hi d e l]

theorem template_last (R d : ℕ) (e : ℕ × ℕ → Bool) : ∀ l : List (Sym A),
    template R e (l ++ [Sum.inr (R, d)]) = template R e l
  | [] => by simp [template]
  | Sum.inl a :: l => by
    simp only [List.cons_append, template, headOn_last, template_last R d e l]
  | Sum.inr p :: l => by
    simp only [List.cons_append, template, headOn_last, template_last R d e l]
    by_cases hp : p.1 = R
    · simp [hp]
    · rw [childOn_last hp]

theorem headOn_congr {R : ℕ} {e e' : ℕ × ℕ → Bool} : ∀ {l : List (Sym A)},
    (∀ p ∈ vars l, e p = e' p) → headOn R e l = headOn R e' l
  | [], _ => rfl
  | Sum.inl _ :: _, _ => rfl
  | Sum.inr p :: l, h => by
    simp only [headOn, h p (by simp [vars]),
      headOn_congr (l := l) fun q hq => h q (by simp [vars, hq])]

theorem childOn_congr {i : ℕ} {e e' : ℕ × ℕ → Bool} : ∀ {l : List (Sym A)},
    (∀ p ∈ vars l, e p = e' p) → childOn i e l = childOn i e' l
  | [], _ => rfl
  | Sum.inl _ :: _, _ => rfl
  | Sum.inr p :: l, h => by
    simp only [childOn, h p (by simp [vars]),
      childOn_congr (l := l) fun q hq => h q (by simp [vars, hq])]

theorem template_agree {R : ℕ} {e e' : ℕ × ℕ → Bool} : ∀ {l : List (Sym A)},
    (∀ p ∈ vars l, e p = e' p) → template R e l = template R e' l
  | [], _ => rfl
  | Sum.inl a :: l, h => by
    simp only [template, headOn_congr (l := l) h, template_agree (l := l) h]
  | Sum.inr p :: l, h => by
    have h' : ∀ q ∈ vars l, e q = e' q := fun q hq => h q (by simp [vars, hq])
    simp only [template, h p (by simp [vars]), headOn_congr h', childOn_congr h', template_agree h']

/-- Lengthen the last word. -/
def app (w : List A) : Tup A → Tup A
  | [] => []
  | [c] => [c ++ w]
  | c :: c' :: C => c :: app w (c' :: C)

theorem app_pre (w u : List A) (C : Tup A) : app w (pre u C) = pre u (app w C) ∨ C = [] := by
  rcases C with _ | ⟨c, _ | ⟨c', C⟩⟩
  · exact Or.inr rfl
  · left; simp [pre, app]
  · left; simp [pre, app]

theorem cut_last {R i : ℕ} (hi : i ≠ R) (d : ℕ) (ζ : ℕ → Tup A) : ∀ l : List (Sym A),
    cut i ζ (l ++ [Sum.inr (R, d)]) = app (comp (ζ R) d) (cut i ζ l)
  | [] => by simp [cut, hi.symm, pre, app]
  | Sum.inl a :: l => by
    simp only [List.cons_append, cut, cut_last hi d ζ l]
    exact ((app_pre _ _ _).resolve_right (cut_ne_nil i ζ l)).symm
  | Sum.inr p :: l => by
    simp only [List.cons_append, cut, cut_last hi d ζ l]
    split_ifs
    · obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil (cut_ne_nil i ζ l)
      rw [hC]; rfl
    · exact ((app_pre _ _ _).resolve_right (cut_ne_nil i ζ l)).symm

theorem app_length (w : List A) : ∀ C : Tup A, (app w C).length = C.length
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: C => by simp [app, app_length w (c' :: C)]

theorem comp_app (w : List A) : ∀ (C : Tup A) (j : ℕ), j + 1 < C.length →
    comp (app w C) j = comp C j
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | c :: c' :: C, 0, _ => rfl
  | c :: c' :: C, j+1, h => by
    have := comp_app w (c' :: C) j (by simpa using h)
    simpa [app, comp] using this

theorem comp_pre (u : List A) (C : Tup A) (j : ℕ) : comp (pre u C) (j+1) = comp C (j+1) ∨ C = [] := by
  rcases C with _ | ⟨c, C⟩
  · exact Or.inr rfl
  · left; simp [pre, comp]

variable [Semigroup S] {G : Grammar A N} {s : PosWord A →ₙ* S}

theorem same_inner {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs ws : Tup A}
    (hg : gaps vs (G.fan X) = gaps ws (G.fan X)) (ys : ℕ → Tup A) :
    ∃ L : List (Sym A), join r.rank 0 r.body =
        Sum.inr (r.rank, 0) :: (L ++ [Sum.inr (r.rank, 0 + r.body.length)]) ∧
      SameMask L (Function.update ys r.rank vs) (Function.update ys r.rank ws) := by
  have hb : r.body.length = G.fan X := G.rows _ _ hr
  have hb0 : r.body ≠ [] := by
    intro h; have := G.fan_pos X; rw [← hb, h] at this; exact absurd this (Nat.lt_irrefl 0)
  obtain ⟨L, h1, h2⟩ := join_mid r.rank r.body 0 hb0
  refine ⟨L, h1, ?_⟩
  intro p hp
  rcases h2 p hp with ⟨a, b, c⟩ | h
  · rw [a, Function.update_self, Function.update_self]
    have hm : p.2 ∈ gaps vs (G.fan X) ↔ p.2 ∈ gaps ws (G.fan X) := by rw [hg]
    rw [mem_gaps, mem_gaps] at hm
    have hin : 1 ≤ p.2 ∧ p.2 < G.fan X := ⟨b, by rw [← hb]; simpa using c⟩
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    exact ⟨fun h => (hm.mp ⟨hin, h⟩).2, fun h => (hm.mpr ⟨hin, h⟩).2⟩
  · have := (G.bound _ _ hr p h).ne
    rw [Function.update_of_ne this, Function.update_of_ne this]

/-- The set J of a child depends on the words around the head only through J. -/
theorem down_gaps_words {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs ws : Tup A}
    (hg : gaps vs (G.fan X) = gaps ws (G.fan X)) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, (ys i).length = G.fan (r.child i)) {i : ℕ} (hi : i < r.rank) :
    gaps (down vs r i ys) (ys i).length = gaps (down ws r i ys) (ys i).length := by
  obtain ⟨L, h1, hS⟩ := same_inner hr hg ys
  have hne : i ≠ r.rank := hi.ne
  have hlen : ∀ us : Tup A, (cut i (Function.update ys r.rank us) L).length = (ys i).length + 1 := by
    intro us
    have := down_length hr hi us ys
    rw [down, h1] at this
    simp only [cut, hne.symm, if_false] at this
    rw [pre_length _ (cut_ne_nil _ _ _), cut_last hne, app_length] at this
    rw [this, hk i hi]
  have key : ∀ us : Tup A, ∀ j, 1 ≤ j → j < (ys i).length →
      comp (down us r i ys) j = comp (cut i (Function.update ys r.rank us) L) j := by
    intro us j h3 h4
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rw [down, h1]
    simp only [cut, hne.symm, if_false]
    rw [(comp_pre _ _ _).resolve_right (cut_ne_nil _ _ _), cut_last hne,
      comp_app _ _ _ (by rw [hlen]; omega)]
  ext j
  rw [mem_gaps, mem_gaps]
  refine and_congr_right fun hj => ?_
  rw [key vs j hj.1 hj.2, key ws j hj.1 hj.2, ← List.isEmpty_iff, ← List.isEmpty_iff,
    mask_comp (cut_mask i hS) j]

/-- The rule of P^M depends on the words around the node only through J. -/
theorem refRule_gaps {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs ws : Tup A}
    (hg : gaps vs (G.fan X) = gaps ws (G.fan X)) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, (ys i).length = G.fan (r.child i)) :
    refRule s X r vs ys = refRule s X r ws ys := by
  have hb : r.body.length = G.fan X := G.rows _ _ hr
  obtain ⟨L, h1, hS⟩ := same_inner hr hg ys
  have hT : rawTpl r vs ys = rawTpl r ws ys := by
    unfold rawTpl
    rw [h1]
    have e : ∀ (e : ℕ × ℕ → Bool) (l : List (Sym A)),
        template r.rank e (Sum.inr (r.rank, 0) :: l) = template r.rank e l := by
      intro e l; simp [template]
    rw [e, e, template_last, template_last]
    exact template_agree hS
  have hc := fun i (hi : i < r.rank) => down_gaps_words hr hg hk hi
  have he : symAt s X vs (r.eval ys) = symAt s X ws (r.eval ys) := by
    refine symAt_congr rfl ?_
    have : (r.eval ys).length = G.fan X := by simp [Rule.eval, hb]
    rw [this, hg]
  unfold refRule
  rw [hT, he]
  congr 1
  funext n
  split_ifs with hn
  · exact symAt_congr rfl (hc _ (kept_lt hn).1)
  · rfl

/-- The rule of P^M, with its head, depends only on the rule of G, on J and on the types of the yields
of the children. -/
theorem refined_rule_depends {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs ws : Tup A}
    {ys ys' : ℕ → Tup A} (hk : ∀ i < r.rank, Der G (r.child i) (ys i))
    (ht : ∀ i < r.rank, ty s (ys i) = ty s (ys' i))
    (hg : gaps vs (G.fan X) = gaps ws (G.fan X)) :
    symAt s X vs (r.eval ys) = symAt s X ws (r.eval ys') ∧
      refRule s X r vs ys = refRule s X r ws ys' := by
  refine ⟨symAt_congr (eval_ty hr ht) ?_, ?_⟩
  · have : (r.eval ys).length = G.fan X := by simp [Rule.eval, G.rows _ _ hr]
    rw [this, hg]
  · rw [refRule_gaps hr hg fun i hi => (hk i hi).length, refine_congr hr ht]

/-! ### The number of rules and of words -/

section Count
variable [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

omit [Fintype S] in
theorem ty_of_codes {f : ℕ} {u v : Tup A} (hl : u.length = v.length) (hf : u.length ≤ f)
    (h : ∀ j < f, ((ty s u)[j]?).getD 1 = ((ty s v)[j]?).getD 1) : ty s u = ty s v := by
  apply List.ext_getElem (by simpa [ty, typ] using hl)
  intro j h1 h2
  have := h j (by simp [ty, typ] at h1; omega)
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- At rank at most c each rule of G gives at most 2^{f-1}(|M|+1)^{fc} rules in P^M. -/
theorem rule_count {f c : ℕ} (hF : ∀ X, G.fan X ≤ f) {P : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hc : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ c) :
    (PM G s).Finite ∧ (PM G s).ncard ≤ P.card * (2^(f-1) * ((Fintype.card S + 1)^f)^c) := by
  classical
  have hdata : ∀ π : Symb N S × Rule A (Symb N S), ∃ (x : N × Rule A N) (vs : Tup A)
      (ys : ℕ → Tup A), π ∈ PM G s → x ∈ G.rules ∧ Ctx G x.1 vs ∧
        (∀ i < x.2.rank, Der G (x.2.child i) (ys i)) ∧
        π = (symAt s x.1 vs (x.2.eval ys), refRule s x.1 x.2 vs ys) := by
    intro π
    by_cases h : π ∈ PM G s
    · obtain ⟨X, r, vs, ys, h1, h2, h3, _, h4⟩ := h
      exact ⟨(X, r), vs, ys, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨(G.start, ⟨0, fun _ => G.start, []⟩), [], fun _ => [], fun h' => (h h').elim⟩
  choose x vs ys hx using hdata
  let code : Symb N S × Rule A (Symb N S) →
      (N × Rule A N) × Finset ℕ × (Fin c → Fin f → WithOne S) := fun π =>
    (x π, gaps (vs π) (G.fan (x π).1), fun i j =>
      if i.val < (x π).2.rank then ((ty s (ys π i))[j.val]?).getD 1 else 1)
  let B : Finset ((N × Rule A N) × Finset ℕ × (Fin c → Fin f → WithOne S)) :=
    P ×ˢ ((Finset.Ico 1 f).powerset ×ˢ univ)
  have hmaps : ∀ π ∈ PM G s, code π ∈ (B : Set _) := by
    intro π hπ
    refine Finset.mem_coe.mpr (mem_product.mpr ⟨(hP _).mp (hx π hπ).1,
      mem_product.mpr ⟨mem_powerset.mpr fun j hj => ?_, mem_univ _⟩⟩)
    have := (mem_gaps.mp hj).1
    have := hF (x π).1
    rw [Finset.mem_Ico]; omega
  have hinj : Set.InjOn code (PM G s) := by
    intro π hπ π' hπ' h
    obtain ⟨h1, h2, h3, h4⟩ := hx π hπ
    obtain ⟨h1', h2', h3', h4'⟩ := hx π' hπ'
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    rw [h4, h4']
    rw [← e1] at h3' e2 ⊢
    have hty : ∀ i < (x π).2.rank, ty s (ys π i) = ty s (ys π' i) := by
      intro i hi
      have hic : i < c := hi.trans_le (hc _ _ h1)
      refine ty_of_codes (f := f) (by rw [(h3 i hi).length, (h3' i hi).length])
        (by rw [(h3 i hi).length]; exact hF _) fun j hj => ?_
      have := congrFun (congrFun e3 ⟨i, hic⟩) ⟨j, hj⟩
      rw [← e1] at this
      simpa [hi] using this
    obtain ⟨a, b⟩ := refined_rule_depends (s := s) h1 h3 hty e2
    exact Prod.ext a b
  have hfin : (PM G s).Finite := Set.Finite.of_finite_image
    (B.finite_toSet.subset (Set.image_subset_iff.mpr hmaps)) hinj
  refine ⟨hfin, (Set.ncard_le_ncard_of_injOn code hmaps hinj B.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_Finset, card_product, card_product, card_powerset, Nat.card_Ico, card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (WithOne S) = Fintype.card S + 1 from Fintype.card_option]

/-- The witness set has O(|G|) words when the rank is at most c. -/
theorem wit_count [LinearOrder A] [Fintype N] {f c : ℕ} (hF : ∀ X, G.fan X ≤ f)
    {P : Finset (N × Rule A N)} (hP : ∀ x, x ∈ G.rules ↔ x ∈ P)
    (hc : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ c) : (Wit G s).ncard ≤
      (2^(f-1) * (Fintype.card S + 1)^f + 2^(f-1) * ((Fintype.card S + 1)^f)^c + 1) * size P := by
  classical
  obtain ⟨p1, p2⟩ := rule_count (s := s) hF hP hc
  have hV := symbols_finite (G := G) (s := s)
  have hVc : (VM G s).ncard ≤ Fintype.card N * (2^(f-1) * (Fintype.card S + 1)^f) := by
    have e : hV.toFinset = univ.biUnion fun X : N => hV.toFinset.filter fun σ => σ.1 = X := by
      ext σ; simp
    rw [Set.ncard_eq_toFinset_card _ hV, e]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul univ _ (2^(f-1) * (Fintype.card S + 1)^f) fun X _ => ?_).trans
      (by simp)
    have := (symbol_count (s := s) hF X).2
    rw [← Set.ncard_coe_Finset]
    refine le_trans (le_of_eq ?_) this
    congr 1; ext σ; simp
  have e : Wit G s ⊆ ((fun σ => fill (chi G s σ) (omega G s σ)) '' VM G s ∪
      (fun π : Symb N S × Rule A (Symb N S) => fill (chi G s π.1) (omegaRule G s π.2)) '' PM G s) ∪
        {[]} := by
    rintro w ((⟨σ, hσ, rfl⟩ | ⟨π, hπ, rfl⟩) | hw)
    · exact Or.inl (Or.inl ⟨σ, hσ, rfl⟩)
    · exact Or.inl (Or.inr ⟨π, hπ, rfl⟩)
    · exact Or.inr hw.2
  have hs1 : Fintype.card N ≤ size P := by unfold size; omega
  have hs2 : P.card ≤ size P := by
    have : ∑ _x ∈ P, 1 ≤ ∑ x ∈ P, (1 + x.2.rank + (x.2.body.flatten).length) :=
      Finset.sum_le_sum fun _ _ => by omega
    unfold size; simp at this ⊢; omega
  have hs3 : 1 ≤ size P := by
    have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
    omega
  have fin1 := hV.image fun σ => fill (chi G s σ) (omega G s σ)
  have fin2 := p1.image fun π : Symb N S × Rule A (Symb N S) =>
    fill (chi G s π.1) (omegaRule G s π.2)
  calc (Wit G s).ncard ≤ _ := Set.ncard_le_ncard e ((fin1.union fin2).union (Set.finite_singleton _))
    _ ≤ ((VM G s).ncard + (PM G s).ncard) + 1 := by
      refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ (Set.ncard_singleton _).le)
      exact (Set.ncard_union_le _ _).trans
        (Nat.add_le_add (Set.ncard_image_le hV) (Set.ncard_image_le p1))
    _ ≤ (size P * (2^(f-1) * (Fintype.card S + 1)^f) +
          size P * (2^(f-1) * ((Fintype.card S + 1)^f)^c)) + size P :=
      Nat.add_le_add (Nat.add_le_add (hVc.trans (Nat.mul_le_mul_right _ hs1))
        (p2.trans (Nat.mul_le_mul_right _ hs2))) hs3
    _ = _ := by ring

end Count

/-- Corollary 3.11, first part, for the witness set itself: at rank at most c the set Wit_≡(G^M) is a
characteristic sample with O(|G|) words, each of polynomial length. -/
theorem witness_samples {A S : Type} [LinearOrder A] [Fintype A] [Semigroup S] [Fintype S]
    [DecidableEq S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    {f h c : ℕ} (hf : 0 < f) (hfh : f ≤ h) (ok : 2 ≤ h ∨ FibreCondition I s) :
    ∃ (c₀ : ℕ) (p : ℕ → ℕ), PolyB p ∧ ∀ {N : Type} [Fintype N] (G : Grammar A N)
      (P : Finset (N × Rule A N)) (t : ℕ), Presents s f h G P t →
      (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ c) →
      IsCharacteristic (fun K => lang (MRecCap s K f c)) (lang G) (Wit G s) ∧
        (Wit G s).ncard ≤ c₀ * size P ∧ ∀ w ∈ Wit G s, w.length ≤ p (size P + t) := by
  obtain ⟨p, hp, h1⟩ := witness_short I s onto hf hfh ok
  refine ⟨_, p, hp, fun G P t hP hr => ⟨?_, wit_count hP.fan hP.table hr, h1 G P t hP⟩⟩
  exact (witness_characteristic (Presents.target hP hfh) hf hP.table).2.1 c hr

/-! ### Presentations with good rules -/

/-- Forget the second index of a variable. -/
def skel : Sym A → A ⊕ ℕ
  | Sum.inl a => Sum.inl a
  | Sum.inr p => Sum.inr p.1

theorem skel_shift (i : ℕ) (x : Sym A) : skel (shSym i x) = skel x := by
  rcases x with a | p
  · rfl
  · simp only [shSym]; split_ifs <;> rfl

theorem skel_rows (i : ℕ) (ρ : List (List (Sym A))) :
    (ρ.map (List.map (shSym i))).map (List.map skel) = ρ.map (List.map skel) := by
  simp only [List.map_map]
  refine List.map_congr_left fun row _ => ?_
  simp only [Function.comp_apply, List.map_map]
  exact List.map_congr_left fun x _ => skel_shift i x

/-- The variables are determined by the first indices and the order. -/
theorem eq_of_skel : ∀ {l m : List (Sym A)}, l.map skel = m.map skel →
    (∀ i, (vars l).filter (fun p => decide (p.1 = i)) = (vars m).filter fun p => decide (p.1 = i)) →
      l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: m, h, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases x with a | ⟨i, j⟩ <;> rcases y with b | ⟨i', j'⟩
    · have : a = b := by simpa [skel] using h.1
      rw [this, eq_of_skel h.2 hv]
    · simp [skel] at h
    · simp [skel] at h
    · obtain rfl : i = i' := by simpa [skel] using h.1
      have h0 := hv i
      simp only [vars, List.filter_cons, decide_true, if_true, List.cons.injEq, Prod.mk.injEq,
        true_and] at h0
      rw [h0.1, eq_of_skel h.2 fun k => ?_]
      have := hv k
      by_cases hk : i = k
      · subst hk; exact h0.2
      · simpa [vars, hk] using this

theorem rows_of_skel : ∀ {ρ B : List (List (Sym A))},
    ρ.map (List.map skel) = B.map (List.map skel) → ρ.flatten = B.flatten → ρ = B
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: ρ, b :: B, h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatten_cons] at hf
    have hl : r.length = b.length := by simpa using congrArg List.length h.1
    obtain ⟨h1, h2⟩ := List.append_inj hf hl
    rw [h1, rows_of_skel h.2 h2]

theorem template_row {R : ℕ} {e : ℕ × ℕ → Bool} {m : List (Sym A)} (hm : headOn R e m = false)
    (hc : ∀ i ≠ R, childOn i e m = false) : ∀ row : List (Sym A), row ≠ [] → General.Sep row →
    (∀ p ∈ vars row, p.1 ≠ R ∧ e p = false) →
      (template R e (row ++ m)).map (List.map skel) =
        row.map skel :: (template R e m).map (List.map skel)
  | [], h, _, _ => (h rfl).elim
  | x :: row, _, hs, hv => by
    -- the symbol x starts a new row exactly if it is the last one of its row
    have put : ∀ (y : Sym A) (ρ : List (List (Sym A))), skel y = skel x →
        ρ.map (List.map skel) = (template R e (row ++ m)).map (List.map skel) →
        (putSym (headOn R e (row ++ m)) y ρ).map (List.map skel) =
          (x :: row).map skel :: (template R e m).map (List.map skel) := by
      intro y ρ hy hρ
      rcases row with _ | ⟨z, row⟩
      · simp only [List.nil_append, hm] at hρ ⊢
        rw [← hρ]
        cases ρ <;> simp [putSym, hy]
      · have ih := template_row hm hc (z :: row) (List.cons_ne_nil _ _) hs.tail
          fun p hp => hv p (by rcases x with a | q <;> simp [vars] at hp ⊢ <;> tauto)
        have hh : headOn R e (z :: row ++ m) = true := by
          rcases z with b | q
          · rfl
          · obtain ⟨h1, h2⟩ := hv q (by rcases x with a | q' <;> simp [vars])
            simp [headOn, h1, h2]
        rw [hh]
        rw [ih] at hρ
        cases ρ with
        | nil => simp at hρ
        | cons r ρ =>
          simp only [List.map_cons, List.cons.injEq] at hρ
          simp [putSym, hy, hρ.1, hρ.2]
    rcases x with a | p
    · exact put _ _ rfl rfl
    · obtain ⟨h1, h2⟩ := hv p (by simp [vars])
      have h3 : childOn p.1 e (row ++ m) = false := by
        rcases row with _ | ⟨z, row⟩
        · exact hc _ h1
        · rcases z with b | q
          · rfl
          · obtain ⟨_, h4⟩ := hv q (by simp [vars])
            have : q.1 ≠ p.1 := by
              intro h
              exact (List.chain'_cons.mp hs).1 p.1 p.2 q.2 rfl (by rw [← h])
            simp [childOn, h4, this]
      simp only [List.cons_append, template, h1, h2, h3, decide_false, Bool.or_false,
        Bool.false_eq_true, if_false]
      exact put _ _ rfl (skel_rows _ _)

theorem template_good {R : ℕ} {e : ℕ × ℕ → Bool} (rows : List (List (Sym A))) : ∀ g,
    (∀ row ∈ rows, row ≠ [] ∧ General.Sep row) → (∀ p ∈ vars rows.flatten, p.1 ≠ R ∧ e p = false) →
    (∀ j, g < j → j < g + rows.length → e (R, j) = false) →
    (template R e (join R g rows)).map (List.map skel) = rows.map (List.map skel) := by
  induction rows with
  | nil => intro g _ _ _; simp [join, template]
  | cons row rows ih =>
    intro g h1 h2 h3
    have e1 : template R e (join R g (row :: rows)) = template R e (row ++ join R (g+1) rows) := by
      simp [join, template]
    have hlast : headOn R e (join R (g+1) rows) = false ∧
        ∀ i ≠ R, childOn i e (join R (g+1) rows) = false := by
      rcases rows with _ | ⟨row', rows⟩
      · exact ⟨by simp [join, headOn], fun i hi => by simp [join, childOn, hi.symm]⟩
      · have := h3 (g+1) (by omega) (by simp)
        exact ⟨by simp [join, headOn, this], fun i hi => by simp [join, childOn, this, hi.symm]⟩
    rw [e1, template_row hlast.1 hlast.2 row (h1 row (by simp)).1 (h1 row (by simp)).2
      fun p hp => h2 p (by simp [vars_append, hp])]
    rw [ih (g+1) (fun r hr => h1 r (by simp [hr])) (fun p hp => h2 p (by
      rw [List.flatten_cons, vars_append]; exact List.mem_append_right _ hp))
      fun j a b => h3 j (by omega) (by simp only [List.length_cons]; omega)]
    rfl

/-- If all rules of G are good, a node with rule A → ρ(B₁,…,B_k) gives the rule
A^t → ρ(B₁^{t₁},…,B_k^{t_k}) with the same template. -/
theorem good_rules (hG : ∀ X r, (X, r) ∈ G.rules → GoodRule r) {X : N} {r : Rule A N}
    (hr : (X, r) ∈ G.rules) {vs : Tup A} (hv : Ctx G X vs) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) :
    (refRule s X r vs ys).rank = r.rank ∧ (refRule s X r vs ys).body = r.body ∧
      (∀ i < r.rank, (refRule s X r vs ys).child i = (r.child i, ty s (ys i), ∅)) ∧
      symAt s X vs (r.eval ys) = (X, ty s (r.eval ys), ∅) := by
  have hpos : ∀ i < r.rank, Pos (ys i) := fun i hi => good_pos (der_good hG (hk i hi))
  have hnz : ∀ i < r.rank, NZ (ys i) := by
    intro i hi
    have hl := (hk i hi).length
    have := G.fan_pos (r.child i)
    obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (l := ys i) (by intro h; rw [h] at hl; simp at hl; omega)
    exact ⟨a, by rw [h]; simp, hpos i hi a (by rw [h]; simp)⟩
  have hkept : kept r ys = List.range r.rank := by
    unfold kept
    rw [List.filter_eq_self]
    intro i hi
    simpa using hnz i (List.mem_range.mp hi)
  have hsym : ∀ {Y : N} {us u : Tup A}, Ctx G Y us → Der G Y u → NZ u →
      symAt s Y us u = (Y, ty s u, ∅) := by
    intro Y us u h1 h2 h3
    have := (good_symbols (s := s) hG (σ := symAt s Y us u) ⟨h1, h2, rfl, h3⟩).1
    exact Prod.ext rfl (Prod.ext rfl this)
  have hsk : (rawTpl r vs ys).map (List.map skel) = r.body.map (List.map skel) := by
    refine template_good r.body 0 (hG _ _ hr) (fun p hp => ?_) fun j h1 h2 => ?_
    · obtain ⟨h1, h2⟩ := child_index hr hp
      refine ⟨h1.ne, ?_⟩
      simp only [emp]
      rw [Function.update_of_ne h1.ne]
      simpa using comp_ne (hpos _ h1) (by rw [(hk _ h1).length]; exact h2)
    · simp only [emp]
      rw [Function.update_self]
      have h3 := good_context (ctx_good hG hv)
      rw [G.rows _ _ hr] at h2
      simpa using inner_comp h3.1 h1 (by rw [h3.2]; omega)
  have hbody : rawTpl r vs ys = r.body := by
    refine rows_of_skel hsk (eq_of_skel ?_ fun i => ?_)
    · have := congrArg List.flatten hsk
      simpa only [List.map_flatten] using this
    · by_cases hi : i < r.rank
      · obtain ⟨_, h2, _⟩ := raw_annot hr hv.length hk
        rw [h2.ord i hi, G.ordered _ _ hr i hi]
        have hc := kidTr_tr hr (vs := vs) hk hi
        have hc' := (good_symbols (s := s) hG (σ := symAt s (r.child i) (down vs r i ys) (ys i))
          ⟨.step hv hr hi ys fun j hj _ => hk j hj, hk i hi, rfl, hnz i hi⟩).2
        have hc'' : kidTr r vs ys i = ys i := hc.trans hc'
        simp only [hc'', (hk i hi).length]
      · have h1 : ∀ p ∈ vars (rawTpl r vs ys).flatten, ¬ p.1 = i := by
          intro p hp h
          have := mem_kept.mp (raw_var hr hv.length hk hp)
          omega
        have h2 : ∀ p ∈ vars r.body.flatten, ¬ p.1 = i := by
          intro p hp h
          have := G.bound _ _ hr p hp
          omega
        rw [List.filter_eq_nil_iff.mpr (by simpa using h1),
          List.filter_eq_nil_iff.mpr (by simpa using h2)]
  have hidx : ∀ i < r.rank, (List.range r.rank).idxOf i = i := by
    intro i hi
    have := List.idxOf_getElem (List.nodup_range (n := r.rank)) i (by simpa using hi)
    simpa using this
  refine ⟨by change (kept r ys).length = _; rw [hkept]; simp, ?_, ?_, ?_⟩
  · change (rawTpl r vs ys).map (List.map (renum (kept r ys))) = _
    rw [hbody, hkept]
    conv_rhs => rw [← List.map_id r.body]
    refine List.map_congr_left fun row hrow => ?_
    conv_rhs => rw [id, ← List.map_id row]
    refine List.map_congr_left fun x hx => ?_
    rcases x with a | p
    · rfl
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx
      have hp := G.bound _ _ hr p (mem_vars_flatten hrow (by rw [hl]; simp [vars_append, vars]))
      simp only [renum, hidx _ hp, id]
  · intro i hi
    have hn : i < (kept r ys).length := by rw [hkept]; simpa using hi
    have e : (kept r ys)[i] = i := by simp only [hkept, List.getElem_range]
    rw [refine_child hn, e]
    exact hsym (.step hv hr hi ys fun j hj _ => hk j hj) (hk i hi) (hnz i hi)
  · refine hsym hv (.node hr ys hk) ?_
    have hD := good_pos (der_good hG (Der.node hr ys hk))
    have hl := (Der.node hr ys hk).length
    have := G.fan_pos X
    obtain ⟨a, l, h⟩ := List.exists_cons_of_ne_nil (l := r.eval ys)
      (by intro h; rw [h] at hl; simp at hl; omega)
    exact ⟨a, by rw [h]; simp, hD a (by rw [h]; simp)⟩

end P13.Printed
