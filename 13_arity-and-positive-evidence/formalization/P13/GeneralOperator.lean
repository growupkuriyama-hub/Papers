import P13.GeneralWitness
import P13.GeneralTheorem29
import P13.NativeOrdinaryReverse

/-! Definition 3.1 in the form used for arbitrary MCFGs gives derivations of the
checked tuple operator. -/
namespace P13.General

open Finset P11.FixedTyping P13.TupleContext P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG (Symbol Var readVars enumerate)
open P13.MCFG.TupleLearning (Objects Operation)

variable {A S : Type*} [Semigroup S]

theorem ofList_ne {u : List A} (h : u ≠ []) : (FreeMonoid.ofList u : Word A) ≠ 1 :=
  fun e => h (FreeMonoid.ofList.injective e)

/-- A list of d nonempty words as a tuple. -/
def toTuple (d : ℕ) (x : Tup A) (hx : Pos x) (hl : x.length = d) : Tuple A d :=
  fun i => ⟨FreeMonoid.ofList (x[i.val]'(by omega)), ofList_ne (hx _ (List.getElem_mem _))⟩

theorem exists_tupleContext {d : ℕ} (hd : 0 < d) {D : Tup A} (hD : D.length = d+1) (hi : Inner D) :
    ∃ E : TupleContext A d, ∀ (z : Tup A) (hz : Pos z) (hl : z.length = d),
      (E.fill (toTuple d z hz hl)).toList = General.fill D z := by
  refine ⟨⟨FreeMonoid.ofList (comp D 0), fun i => ⟨FreeMonoid.ofList (comp D (i.val+1)),
    ofList_ne (inner_comp hi (by omega) (by omega))⟩, FreeMonoid.ofList (comp D d)⟩, ?_⟩
  intro z hz hl
  rw [fill_context hd _ _ (comp D) rfl (fun _ => rfl) rfl, ← hD, comp_range]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro n _ _
  simp [toTuple]

theorem toTuple_type (s : PosWord A →ₙ* S) {d : ℕ} {x z : Tup A} (hx : Pos x) (hz : Pos z)
    (hl : x.length = d) (hl' : z.length = d) (h : typ (ofHom s) x = typ (ofHom s) z) :
    type s (toTuple d x hx hl) = type s (toTuple d z hz hl') := by
  funext i
  have h1 : (ofHom s).ty (x[i.val]'(by omega)) = (ofHom s).ty (z[i.val]'(by omega)) := by
    have := List.getElem_of_eq h (i := i.val) (by simp [typ]; omega)
    simpa [typ] using this
  exact WithOne.coe_inj.mp ((ofHom_pos s (ofList_ne (hx _ (List.getElem_mem _)))).symm.trans
    (h1.trans (ofHom_pos s (ofList_ne (hz _ (List.getElem_mem _))))))

/-- The words of the data as lists. -/
def dataSet (K : Finset (Word A)) : Set (List A) := {w | FreeMonoid.ofList w ∈ K}

theorem mem_data_iff {K : Finset (Word A)} {w : Word A} : w ∈ K ↔ w.toList ∈ dataSet K := Iff.rfl

theorem pos_rows {R : ℕ} {ρ : List (List (Sym A))} {xs : ℕ → Tup A} {n : ℕ → ℕ} (h : Tpl R n ρ)
    (hn : ∀ i < R, (xs i).length = n i) (hx : ∀ i < R, Pos (xs i)) :
    Pos (ρ.map (General.spell xs)) := by
  intro u hu
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hu
  refine spell_ne (h.rows row hrow).1 fun p hp => ?_
  obtain ⟨h1, h2⟩ := h.index (mem_vars_flatten hrow hp)
  exact comp_ne (hx _ h1) (by rw [hn _ h1]; exact h2)

theorem MD.props {T : Type*} [Monoid T] {τ : Typing A T} {K : Set (List A)} {f r : ℕ} {x o : Tup A}
    (h : MD τ K f r x o) : Pos x ∧ Pos o ∧ o.length = x.length ∧ 0 < x.length ∧ x.length ≤ f := by
  induction h with
  | link ht hx _ _ _ _ _ _ ih =>
    have := typ_len ht
    exact ⟨hx, ih.2.1, by rw [ih.2.2.1, this], by omega, by omega⟩
  | dec hR hρ hne hρf hl hx hv hf _ _ _ _ _ =>
    refine ⟨pos_rows hρ (fun _ _ => rfl) hx, pos_rows hρ hl hv, by simp, ?_, by simpa using hρf⟩
    simpa using List.length_pos_iff.mpr hne

/-! ### Templates in the two formats -/

section Convert
variable {k : ℕ} {arity : Fin k → ℕ} (e : Fin k → ℕ)

def back : Symbol A arity → Sym A
  | Sum.inl a => Sum.inl a
  | Sum.inr v => Sum.inr (e v.1, v.2.val)

def backVar (v : Var arity) : ℕ × ℕ := (e v.1, v.2.val)

theorem backVar_injective (he : Function.Injective e) :
    Function.Injective (backVar (arity := arity) e) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [backVar, Prod.mk.injEq] at h
  obtain rfl := he h.1
  obtain rfl := Fin.ext h.2
  rfl

theorem vars_back (l : List (Symbol A arity)) :
    vars (l.map (back e)) = (readVars l).map (backVar e) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with a | v
    · simpa [back, vars, readVars] using ih
    · simp [back, vars, readVars, ih, backVar]

theorem spell_back {xs : ℕ → Tup A} (hx : ∀ j, Pos (xs (e j)))
    (hl : ∀ j, (xs (e j)).length = arity j) (l : List (Symbol A arity)) :
    (P13.MCFG.spell (fun j => toTuple _ (xs (e j)) (hx j) (hl j)) l).toList =
      General.spell xs (l.map (back e)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [P13.MCFG.spell_cons, FreeMonoid.toList_mul, ih]
    rcases a with a | v
    · rfl
    · have : comp (xs (e v.1)) v.2.val = (xs (e v.1))[v.2.val]'(by rw [hl]; exact v.2.isLt) := by
        simp [comp, List.getElem?_eq_getElem (show v.2.val < (xs (e v.1)).length by
          rw [hl]; exact v.2.isLt)]
      simp only [List.map_cons, back, General.spell, this]
      rfl

theorem enumerate_count [DecidableEq (Var arity)] (v : Var arity) :
    (enumerate arity).count v = 1 := by
  have hn : (enumerate arity).Nodup := by
    unfold enumerate
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      refine List.nodup_ofFn.mpr fun a b h => ?_
      simpa using h
    · rw [List.pairwise_ofFn]
      intro i j hij a ha hb
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨y, hy⟩ := List.mem_ofFn.mp hb
      have := congrArg Sigma.fst hy
      simp only at this
      omega
  refine List.count_eq_one_of_mem hn ?_
  unfold enumerate
  rw [List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨v.1, rfl⟩, List.mem_ofFn.mpr ⟨v.2, rfl⟩⟩

end Convert

theorem exists_rows {α β : Type*} (φ : α → β) : ∀ l : List β, (∀ b ∈ l, ∃ a, φ a = b) →
    ∃ l' : List α, l'.map φ = l
  | [], _ => ⟨[], rfl⟩
  | b :: l, h => by
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨l', hl⟩ := exists_rows φ l fun b hb => h b (by simp [hb])
    exact ⟨a :: l', by simp [ha, hl]⟩

/-- A good template on lists is an operation of the tuple operator. The children with
no component are dropped. -/
theorem exists_operation {R f : ℕ} {ρ : List (List (Sym A))} {xs : ℕ → Tup A}
    (h : Tpl R (fun i => (xs i).length) ρ) {dst : Fin f} (hd : ρ.length = dst.val+1)
    (hf : ∀ i < R, (xs i).length ≤ f) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (src : Fin k → Fin f) (p : Operation A k src dst), k ≤ R ∧
      (∀ j, e j < R ∧ xs (e j) ≠ []) ∧ (∀ j, (xs (e j)).length = (src j).val+1) ∧
      ∀ (ys : ℕ → Tup A) (hy : ∀ j, Pos (ys (e j)))
        (hl : ∀ j, (ys (e j)).length = (src j).val+1) (hP : Pos (ρ.map (General.spell ys)))
        (hL : (ρ.map (General.spell ys)).length = dst.val+1),
        p.val.eval (fun j => toTuple _ (ys (e j)) (hy j) (hl j)) = toTuple _ _ hP hL := by
  classical
  let J := (range R).filter fun i => xs i ≠ []
  let e : Fin J.card → ℕ := fun j => (J.equivFin.symm j).val
  have he : Function.Injective e := fun a b hab =>
    J.equivFin.symm.injective (Subtype.ext hab)
  have hJ : ∀ j, e j < R ∧ xs (e j) ≠ [] := fun j => by
    have := (J.equivFin.symm j).property
    exact ⟨mem_range.mp (mem_filter.mp this).1, (mem_filter.mp this).2⟩
  have hsur : ∀ i < R, xs i ≠ [] → ∃ j, e j = i := fun i hi hx =>
    ⟨J.equivFin ⟨i, by simp [J, hi, hx]⟩, by simp [e]⟩
  have hpos : ∀ j, 0 < (xs (e j)).length := fun j => List.length_pos_iff.mpr (hJ j).2
  let src : Fin J.card → Fin f := fun j =>
    ⟨(xs (e j)).length - 1, by have := hf _ (hJ j).1; have := hpos j; omega⟩
  have hsrc : ∀ j, (xs (e j)).length = (src j).val+1 := fun j => by
    have := hpos j; simp only [src]; omega
  let arity : Fin J.card → ℕ := fun j => (src j).val+1
  have hrow : ∀ i : Fin (dst.val+1), ∃ row : List (Symbol A arity),
      row.map (back e) = ρ[i.val]'(by omega) := by
    intro i
    refine exists_rows _ _ fun b hb => ?_
    rcases b with a | p
    · exact ⟨Sum.inl a, rfl⟩
    · have hp : p ∈ vars ρ.flatten := by
        refine mem_vars_flatten (List.getElem_mem (by omega : i.val < ρ.length)) ?_
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hb
        rw [hl]; simp [vars_append, vars]
      obtain ⟨h1, h2⟩ := h.index hp
      have hx : xs p.1 ≠ [] := by intro h0; simp [h0] at h2
      obtain ⟨j, hj⟩ := hsur _ h1 hx
      exact ⟨Sum.inr ⟨j, ⟨p.2, by
        have := hsrc j; rw [hj] at this; change p.2 < (src j).val+1; rw [← this]; exact h2⟩⟩, by
          simp [back, hj]⟩
  choose body hbody using hrow
  have hflat : (List.ofFn body).flatten.map (back e) = ρ.flatten := by
    rw [List.map_flatten, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp [hd])
    intro n h1 h2
    rw [List.getElem_ofFn]
    exact hbody _
  have hord : ∀ j : Fin J.card, (readVars (List.ofFn body).flatten).filter
      (fun v => decide (v.1 = j)) = List.ofFn fun k : Fin (arity j) => (⟨j, k⟩ : Var arity) := by
    intro j
    apply List.map_injective_iff.mpr (backVar_injective (arity := arity) e he)
    have h1 := h.ord (e j) (hJ j).1
    rw [← hflat, vars_back, List.filter_map] at h1
    have h2 : ((fun p : ℕ × ℕ => decide (p.1 = e j)) ∘ backVar (arity := arity) e) =
        fun v : Var arity => decide (v.1 = j) := by
      funext v; simp [backVar, he.eq_iff]
    rw [h2] at h1
    rw [h1, List.map_ofFn, hsrc j]
    apply List.ext_getElem (by simp [arity])
    intro n _ _
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl
  let p : MCFG.Rule A (dst.val+1) arity := ⟨body, fun i h0 => by
      have := (h.rows _ (List.getElem_mem (by omega : i.val < ρ.length))).1
      rw [← hbody i, h0] at this
      exact this rfl, by
      rw [List.perm_iff_count]
      intro v
      rw [enumerate_count]
      have h1 : (readVars (List.ofFn body).flatten).count v =
          ((readVars (List.ofFn body).flatten).filter fun w => decide (w.1 = v.1)).count v :=
        (List.count_filter (by simp)).symm
      rw [h1, hord v.1]
      refine List.count_eq_one_of_mem (List.nodup_ofFn.mpr fun a b h => by simpa using h) ?_
      exact List.mem_ofFn.mpr ⟨v.2, rfl⟩⟩
  refine ⟨J.card, e, src, ⟨p, hord, ?_⟩, (card_filter_le _ _).trans (by simp), hJ, hsrc, ?_⟩
  · intro i l₁ l₂ v w hb hvw
    have hs := (h.rows _ (List.getElem_mem (by omega : i.val < ρ.length))).2
    have hb : body i = _ := hb
    rw [← hbody i, hb, List.map_append, List.map_append, List.append_assoc] at hs
    have := (List.chain'_append.mp hs).2.1
    have := (List.chain'_cons.mp this).1 (e v.1) v.2.val w.2.val rfl
    exact this (by simp [back, hvw])
  · intro ys hy hl hP hL
    funext i
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    change (P13.MCFG.spell _ (body i)).toList = _
    rw [spell_back e hy hl, hbody]
    simp [toTuple]

/-- The derivations on lists are derivations of the printed tuple operator. -/
theorem MD.printed [DecidableEq A] (s : PosWord A →ₙ* S) {K : Finset (Word A)} {f r : ℕ}
    {x o : Tup A} (h : MD (ofHom s) (dataSet K) f r x o) : ∀ (dst : Fin f) (hx : Pos x)
    (ho : Pos o) (h1 : x.length = dst.val+1) (h2 : o.length = dst.val+1),
      PrintedDerives s K r (dst := dst) (toTuple _ x hx h1) (toTuple _ o ho h2) := by
  classical
  induction h with
  | @link x z o D ht _ hz hD hi h3 h4 _ ih =>
    intro dst hx ho h1 h2
    have hzl : z.length = dst.val+1 := by rw [← typ_len ht, h1]
    obtain ⟨E, hE⟩ := exists_tupleContext (d := dst.val+1) (by omega) (by rw [hD, h1]) hi
    have hi := ih dst hz ho hzl h2
    by_cases hne : toTuple _ x hx h1 = toTuple _ z hz hzl
    · rw [hne]; exact hi
    · refine .link E hne (toTuple_type s hx hz h1 hzl ht) ?_ ?_ hi
      · rw [mem_data_iff, hE x hx h1]; exact h3
      · rw [mem_data_iff, hE z hz hzl]; exact h4
  | @dec R ρ xs vs D hR hρ hne hρf hl hx hv hf hD hi h3 _ ih =>
    intro dst hPx hPo h1 h2
    have hd : ρ.length = dst.val+1 := by simpa using h1
    obtain ⟨k, e, src, p, hk, he, hs, hev⟩ := exists_operation hρ hd hf
    obtain ⟨E, hE⟩ := exists_tupleContext (d := dst.val+1) (by omega) (by rw [hD, hd]) hi
    have hvs : ∀ j, (vs (e j)).length = (src j).val+1 := fun j => by rw [hl _ (he j).1, hs]
    rw [← hev xs (fun j => hx _ (he j).1) hs hPx h1, ← hev vs (fun j => hv _ (he j).1) hvs hPo h2]
    refine .decomposition p _ _ E (hk.trans hR) ?_ fun j =>
      ih _ (he j).1 (he j).2 (src j) _ _ _ _
    rw [hev xs (fun j => hx _ (he j).1) hs hPx h1, mem_data_iff, hE _ hPx h1]
    exact h3

end P13.General
