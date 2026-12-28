import P13.PrintedOperator
import P13.GeneralGood

/-! The typed refinement G^M of Section 3.2, for arbitrary presentations. Its symbols are
A^{t,J}, where t is the tuple of types of a yield, an empty component having the fresh
identity as its type, and J is the set of the places j, 1 ≤ j < d, at which the word v_j of the
sentence between the components j and j+1 is empty. The tuple tr_J(u) is defined by cutting,
concatenating and omitting as in the text. Property (∗), (i) and (ii) are proved. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General
open P13.TupleContext hiding fill

variable {A S N : Type*} [Semigroup S]

/-! ### The tuple tr_J(u) -/

/-- Cut the sequence after each j ∉ J and concatenate the words in each segment. The first
entry of the list has number k. -/
def segs {α : Type*} (J : Finset ℕ) : ℕ → List (List α) → List (List α)
  | _, [] => []
  | k, u :: us => match segs J (k+1) us with
    | [] => [u]
    | z :: zs => if k ∈ J then (u ++ z) :: zs else u :: z :: zs

/-- tr_J(u): omit the empty results. -/
def tr {α : Type*} (J : Finset ℕ) (u : List (List α)) : List (List α) :=
  (segs J 1 u).filter fun x => !x.isEmpty

-- the examples of the text
example (a b : A) : tr {1} [[a], [], [b]] = [[a], [b]] := by simp [tr, segs]
example (a b : A) : tr {1, 2} [[a], [], [b]] = [[a, b]] := by simp [tr, segs]

theorem segs_ne {α : Type*} (J : Finset ℕ) (k : ℕ) (u : List α) (us : List (List α)) :
    ∃ z zs, segs J k (u :: us) = z :: zs := by
  simp only [segs]
  split
  · exact ⟨_, _, rfl⟩
  · split_ifs <;> exact ⟨_, _, rfl⟩

/-- J for the words v₀,…,v_d around a node. -/
def gaps (vs : Tup A) (d : ℕ) : Finset ℕ := (Finset.Ico 1 d).filter fun j => (comp vs j).isEmpty

theorem mem_gaps {vs : Tup A} {d j : ℕ} : j ∈ gaps vs d ↔ (1 ≤ j ∧ j < d) ∧ comp vs j = [] := by
  simp [gaps]

theorem not_starts_none (v : List A) : ¬ Starts (([v], []) : Cut A) := by
  rintro ⟨_, _, _, h⟩; simp at h

theorem trace_segs (J : Finset ℕ) : ∀ (y : Tup A) (k : ℕ) (v : List A) (vs : Tup A),
    vs.length = y.length → (∀ j, j + 1 < y.length → (k + j ∈ J ↔ comp vs j = [])) →
    (trace (v :: vs) y).2 = (segs J k y).filter (fun x => !x.isEmpty) ∧
      (Starts (trace (v :: vs) y) ↔ v = [] ∧ ∃ z zs, segs J k y = z :: zs ∧ z ≠ [])
  | [], k, v, vs, _, _ => ⟨rfl, by
      constructor
      · intro h; exact (not_starts_none _ h).elim
      · rintro ⟨_, _, _, h, _⟩; simp [segs] at h⟩
  | u :: ys, k, v, [], hl, _ => by simp at hl
  | u :: ys, k, v, v' :: vs, hl, hJ => by
    have hl : vs.length = ys.length := by simpa using hl
    obtain ⟨i1, i2⟩ := trace_segs J ys (k+1) v' vs hl fun j hj => by
      have := hJ (j+1) (by simpa using hj)
      rw [show k + (j+1) = k+1+j by omega] at this
      simpa [comp] using this
    have hw := (trace_wf (v' :: vs) ys)
    have e : trace (v :: v' :: vs) (u :: ys) = preC v (add u (trace (v' :: vs) ys)) := rfl
    have hsv : Starts (preC v (add u (trace (v' :: vs) ys))) ↔
        v = [] ∧ Starts (add u (trace (v' :: vs) ys)) := by
      by_cases hv : v = []
      · subst hv
        rw [preC_nil (hw.add u).ne_nil]; simp
      · exact ⟨fun h => (not_starts_pre hv _ h).elim, fun h => (hv h.1).elim⟩
    rw [e, hsv]
    change (add u (trace (v' :: vs) ys)).2 = _ ∧ _
    rcases ys with _ | ⟨u', ys⟩
    · have hs : ¬ Starts (trace (v' :: vs) ([] : Tup A)) := not_starts_none _
      rcases u with _ | ⟨a, u⟩
      · refine ⟨by simp [add, segs, trace], ?_⟩
        simp only [add, segs]
        exact and_congr_right fun _ => ⟨fun h => (hs h).elim, by
          rintro ⟨z, zs, h, hz⟩; exact (hz (List.cons.inj h).1.symm).elim⟩
      · refine ⟨by rw [add_new _ _ hs]; simp [segs, trace], ?_⟩
        exact and_congr_right fun _ => ⟨fun _ => ⟨a :: u, [], rfl,
          List.cons_ne_nil a u⟩, fun _ => starts_add (List.cons_ne_nil a u) _⟩
    · obtain ⟨z, zs, hz⟩ := segs_ne J (k+1) u' ys
      have hk : k ∈ J ↔ v' = [] := by
        have := hJ 0 (by simp)
        simpa [comp] using this
      rw [hz] at i1 i2
      have i2' : Starts (trace (v' :: vs) (u' :: ys)) ↔ v' = [] ∧ z ≠ [] := by
        rw [i2]
        exact and_congr_right fun _ => ⟨by rintro ⟨_, _, h, h'⟩; rw [(List.cons.inj h).1]; exact h',
          fun h => ⟨_, _, rfl, h⟩⟩
      have hsg : segs J k (u :: u' :: ys) = if k ∈ J then (u ++ z) :: zs else u :: z :: zs := by
        conv_lhs => rw [segs, hz]
      rw [hsg]
      rcases u with _ | ⟨a, u⟩
      · simp only [add, i1]
        by_cases hkJ : k ∈ J
        · simp only [hkJ, if_true, List.nil_append, i2']
          refine ⟨trivial, and_congr_right fun _ => ?_⟩
          exact ⟨fun h => ⟨_, _, rfl, h.2⟩, by
            rintro ⟨_, _, h, h'⟩; rw [(List.cons.inj h).1]; exact ⟨hk.mp hkJ, h'⟩⟩
        · have hv' : v' ≠ [] := fun h => hkJ (hk.mpr h)
          simp only [hkJ, if_false, i2', hv', false_and, and_false, false_iff]
          refine ⟨by simp, ?_⟩
          rintro ⟨_, _, _, h, h'⟩
          exact h' (List.cons.inj h).1.symm
      · refine ⟨?_, and_congr_right fun _ => ⟨fun _ => ?_, fun _ => starts_add (List.cons_ne_nil a u) _⟩⟩
        · by_cases hkJ : k ∈ J
          · by_cases hz0 : z = []
            · have hs : ¬ Starts (trace (v' :: vs) (u' :: ys)) := fun h => (i2'.mp h).2 hz0
              rw [add_new _ _ hs, i1]; simp [hkJ, hz0]
            · have hs := i2'.mpr ⟨hk.mp hkJ, hz0⟩
              obtain ⟨E, x, xs, hx⟩ := hs
              rw [hx] at i1 ⊢
              have hz1 : (z.isEmpty) = false := by simpa using hz0
              simp only [List.filter_cons, hz1, Bool.not_false, if_true, List.cons.injEq] at i1
              simp [add_starts, hkJ, i1.1, i1.2]
          · have hs : ¬ Starts (trace (v' :: vs) (u' :: ys)) := fun h => hkJ (hk.mpr (i2'.mp h).1)
            rw [add_new _ _ hs, i1]; simp [hkJ]
        · split_ifs
          · exact ⟨_, _, rfl, by simp⟩
          · exact ⟨_, _, rfl, by simp⟩

/-- The trace used in the earlier modules is tr_J. -/
theorem trace_tr {vs y : Tup A} (h : vs.length = y.length + 1) :
    (trace vs y).2 = tr (gaps vs y.length) y := by
  cases vs with
  | nil => simp at h
  | cons v vs =>
    refine (trace_segs (gaps (v :: vs) y.length) y 1 v vs (by simpa using h) fun j hj => ?_).1
    rw [mem_gaps]
    have : comp (v :: vs) (1+j) = comp vs j := by rw [Nat.add_comm]; simp [comp]
    rw [this]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩

/-! ### Symbols and rules -/

/-- The symbols A^{t,J}. -/
abbrev Symb (N S : Type*) := N × List (WithOne S) × Finset ℕ

/-- The yield is not (λ,…,λ). -/
def NZ (u : Tup A) : Prop := ∃ a ∈ u, a ≠ []

/-- The symbol of a node with head X, words vs around it and yield u. -/
noncomputable def symAt (s : PosWord A →ₙ* S) (X : N) (vs u : Tup A) : Symb N S :=
  (X, ty s u, gaps vs u.length)

/-- A node with the symbol σ. -/
structure At (G : Grammar A N) (s : PosWord A →ₙ* S) (σ : Symb N S) (vs u : Tup A) : Prop where
  ctx : Ctx G σ.1 vs
  der : Der G σ.1 u
  sym : symAt s σ.1 vs u = σ
  ne : NZ u

/-- V^M: the symbols that arise. -/
def VM (G : Grammar A N) (s : PosWord A →ₙ* S) : Set (Symb N S) := {σ | ∃ vs u, At G s σ vs u}

open Classical in
/-- The children whose yield is not (λ,…,λ), in order. -/
noncomputable def kept (r : Rule A N) (ys : ℕ → Tup A) : List ℕ :=
  (List.range r.rank).filter fun i => decide (NZ (ys i))

/-- Renumber the children. -/
def renum (l : List ℕ) : Sym A → Sym A
  | Sum.inl a => Sum.inl a
  | Sum.inr p => Sum.inr (l.idxOf p.1, p.2)

/-- The template at a node before the children are renumbered. -/
def rawTpl (r : Rule A N) (vs : Tup A) (ys : ℕ → Tup A) : List (List (Sym A)) :=
  template r.rank (emp (Function.update ys r.rank vs)) (join r.rank 0 r.body)

/-- The rule of P^M at a node with rule r, words vs around it and yields ys of the children. -/
noncomputable def refRule (s : PosWord A →ₙ* S) (X : N) (r : Rule A N) (vs : Tup A)
    (ys : ℕ → Tup A) : Rule A (Symb N S) where
  rank := (kept r ys).length
  child n := if h : n < (kept r ys).length then
      symAt s (r.child (kept r ys)[n]) (down vs r (kept r ys)[n] ys) (ys (kept r ys)[n])
    else symAt s X vs (r.eval ys)
  body := (rawTpl r vs ys).map (List.map (renum (kept r ys)))

/-- P^M. -/
def PM (G : Grammar A N) (s : PosWord A →ₙ* S) : Set (Symb N S × Rule A (Symb N S)) :=
  {π | ∃ X r vs ys, (X, r) ∈ G.rules ∧ Ctx G X vs ∧ (∀ i < r.rank, Der G (r.child i) (ys i)) ∧
    NZ (r.eval ys) ∧ π = (symAt s X vs (r.eval ys), refRule s X r vs ys)}

/-- The yields for a set of rules, as in Definition 2.2. -/
inductive Yield {M : Type*} (P : Set (M × Rule A M)) : M → Tup A → Prop
  | node {σ : M} {r : Rule A M} (h : (σ, r) ∈ P) (zs : ℕ → Tup A)
      (kids : ∀ i < r.rank, Yield P (r.child i) (zs i)) : Yield P σ (r.eval zs)

/-- The language of G^M. All symbols S₀^t are start symbols. -/
def langM (G : Grammar A N) (s : PosWord A →ₙ* S) : Set (List A) :=
  {w | ∃ σ ∈ VM G s, σ.1 = G.start ∧ Yield (PM G s) σ [w]}

variable {G : Grammar A N} {s : PosWord A →ₙ* S}

/-! ### Elementary facts -/

theorem total_zero {u : Tup A} : total u = 0 ↔ ¬ NZ u := by
  induction u with
  | nil => simp [total, NZ]
  | cons a u ih =>
    have : NZ (a :: u) ↔ a ≠ [] ∨ NZ u := by simp [NZ]
    rw [this, not_or, ← ih]
    simp [total]

theorem trace_ne_iff {vs u : Tup A} (h : vs.length = u.length + 1) :
    (trace vs u).2 ≠ [] ↔ NZ u := by
  have h1 := total_trace h
  constructor
  · intro h2
    by_contra h3
    rw [total_zero.mpr h3] at h1
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil h2
    exact total_zero.mp h1 ⟨a, by rw [hl]; simp, (trace_wf vs u).ne a (by rw [hl]; simp)⟩
  · intro h2 h3
    rw [h3] at h1
    exact total_zero.mp h1.symm h2

theorem nz_of_mask {u v : Tup A} (h : mask u = mask v) (hu : NZ u) : NZ v := by
  obtain ⟨a, ha, h0⟩ := hu
  have : false ∈ mask v := by
    rw [← h]; exact List.mem_map.mpr ⟨a, ha, by simpa using h0⟩
  obtain ⟨b, hb, h1⟩ := List.mem_map.mp this
  exact ⟨b, hb, by simpa using h1⟩

theorem nz_iff_of_ty {u v : Tup A} (h : ty s u = ty s v) : NZ u ↔ NZ v :=
  ⟨nz_of_mask (mask_of_typ h), nz_of_mask (mask_of_typ h).symm⟩

theorem gaps_mask {vs ws : Tup A} (h : mask vs = mask ws) (d : ℕ) : gaps vs d = gaps ws d := by
  ext j
  rw [mem_gaps, mem_gaps]
  have := mask_comp h j
  rw [← List.isEmpty_iff, ← List.isEmpty_iff, this]

theorem mem_kept {r : Rule A N} {ys : ℕ → Tup A} {i : ℕ} :
    i ∈ kept r ys ↔ i < r.rank ∧ NZ (ys i) := by simp [kept]

theorem kept_nodup (r : Rule A N) (ys : ℕ → Tup A) : (kept r ys).Nodup :=
  List.nodup_range.filter _

theorem kept_length_le (r : Rule A N) (ys : ℕ → Tup A) : (kept r ys).length ≤ r.rank := by
  simpa using List.length_filter_le (fun i => _) (List.range r.rank)

theorem kept_lt {r : Rule A N} {ys : ℕ → Tup A} {n : ℕ} (h : n < (kept r ys).length) :
    (kept r ys)[n] < r.rank ∧ NZ (ys (kept r ys)[n]) := mem_kept.mp (List.getElem_mem h)

theorem idxOf_kept {r : Rule A N} {ys : ℕ → Tup A} {n : ℕ} (h : n < (kept r ys).length) :
    (kept r ys).idxOf (kept r ys)[n] = n := List.idxOf_getElem (kept_nodup r ys) n h

theorem refine_child {X : N} {r : Rule A N} {vs : Tup A} {ys : ℕ → Tup A} {n : ℕ}
    (h : n < (kept r ys).length) : (refRule s X r vs ys).child n =
      symAt s (r.child (kept r ys)[n]) (down vs r (kept r ys)[n] ys) (ys (kept r ys)[n]) := by
  simp [refRule, h]

/-! ### The template -/

/-- The trace of child i. -/
def kidTr (r : Rule A N) (vs : Tup A) (ys : ℕ → Tup A) (i : ℕ) : Tup A :=
  (trace (down vs r i ys) (ys i)).2

theorem raw_annot {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) :
    (trace vs (r.eval ys)).2 = (rawTpl r vs ys).map (spell (kidTr r vs ys)) ∧
    Tpl r.rank (fun i => (kidTr r vs ys i).length) (rawTpl r vs ys) ∧
    letters (rawTpl r vs ys).flatten = letters r.body.flatten := by
  have := annot_of_fit (T := Unit) (κ := ((X, r), (X, [], [], []), [])) (vs := vs) (ys := ys)
    hr hv hk (template_fit r.rank fun _ _ => rfl)
  exact ⟨this.val, this.tpl, this.lets⟩

theorem kidTr_nil {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A} {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) {i : ℕ} (hi : i < r.rank) :
    kidTr r vs ys i ≠ [] ↔ NZ (ys i) :=
  trace_ne_iff (by rw [down_length hr hi, (hk i hi).length])

theorem raw_var {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) {p : ℕ × ℕ}
    (hp : p ∈ vars (rawTpl r vs ys).flatten) : p.1 ∈ kept r ys := by
  obtain ⟨_, h2, _⟩ := raw_annot hr hv hk
  obtain ⟨h3, h4⟩ := h2.index hp
  refine mem_kept.mpr ⟨h3, (kidTr_nil (vs := vs) hr hk h3).mp ?_⟩
  intro h0
  simp only [h0] at h4
  exact absurd h4 (Nat.not_lt_zero _)

omit [Semigroup S] in
theorem spell_renum {l : List ℕ} {ξ ζ : ℕ → Tup A} : ∀ row : List (Sym A),
    (∀ p ∈ vars row, ζ (l.idxOf p.1) = ξ p.1) → spell ζ (row.map (renum l)) = spell ξ row
  | [], _ => rfl
  | Sum.inl a :: row, h => by
    simp only [List.map_cons, renum, spell, spell_renum row h]
  | Sum.inr p :: row, h => by
    simp only [List.map_cons, renum, spell, h p (by simp [vars]),
      spell_renum row fun q hq => h q (by simp [vars, hq])]

omit [Semigroup S] in
theorem vars_renum (l : List ℕ) (row : List (Sym A)) :
    vars (row.map (renum l)) = (vars row).map fun p => (l.idxOf p.1, p.2) := by
  induction row with
  | nil => rfl
  | cons x row ih => rcases x with a | p <;> simp [renum, vars, ih]

omit [Semigroup S] in
theorem letters_renum (l : List ℕ) (row : List (Sym A)) :
    letters (row.map (renum l)) = letters row := by
  induction row with
  | nil => rfl
  | cons x row ih => rcases x with a | p <;> simp [renum, letters, ih]

/-- The value of a refined rule: from the traces of the children it makes the trace of
the head. -/
theorem refine_eval {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) {zs : ℕ → Tup A}
    (hz : ∀ (n : ℕ) (h : n < (kept r ys).length), zs n = kidTr r vs ys (kept r ys)[n]) :
    (refRule s X r vs ys).eval zs = (trace vs (r.eval ys)).2 := by
  obtain ⟨h1, _, _⟩ := raw_annot hr hv hk
  rw [h1, Rule.eval, refRule, List.map_map]
  refine List.map_congr_left fun row hrow => spell_renum row fun p hp => ?_
  have hm := raw_var hr hv hk (mem_vars_flatten hrow hp)
  have hl := List.idxOf_lt_length_iff.mpr hm
  rw [hz _ hl, List.getElem_idxOf hl]

/-- The refined rule is good, and its variables are those of the kept children. -/
theorem refine_tpl {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) {m : ℕ → ℕ}
    (hm : ∀ (n : ℕ) (h : n < (kept r ys).length), m n = (kidTr r vs ys (kept r ys)[n]).length) :
    Tpl (refRule s X r vs ys).rank m (refRule s X r vs ys).body := by
  obtain ⟨_, h2, _⟩ := raw_annot hr hv hk
  have hvar := fun p => raw_var hr hv hk (p := p)
  have hfl : (refRule s X r vs ys).body.flatten = (rawTpl r vs ys).flatten.map (renum (kept r ys)) :=
    (List.map_flatten ..).symm
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [hfl, vars_renum] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.idxOf_lt_length_iff.mpr (hvar q hq)
  · intro n hn
    have hn : n < (kept r ys).length := hn
    rw [hfl, vars_renum, List.filter_map, hm n hn]
    have h3 := h2.ord _ (kept_lt hn).1
    have e : (vars (rawTpl r vs ys).flatten).filter
        ((fun p : ℕ × ℕ => decide (p.1 = n)) ∘ fun p => ((kept r ys).idxOf p.1, p.2)) =
        (vars (rawTpl r vs ys).flatten).filter fun p => decide (p.1 = (kept r ys)[n]) := by
      refine List.filter_congr fun p hp => ?_
      simp only [Function.comp_apply, decide_eq_decide]
      constructor
      · intro h
        have hl := List.idxOf_lt_length_iff.mpr (hvar p hp)
        rw [← List.getElem_idxOf hl]
        simp only [h]
      · intro h; rw [h]; exact idxOf_kept hn
    rw [e, h3, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, idxOf_kept hn]
  · intro row hrow
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    obtain ⟨h4, h5⟩ := h2.rows row' hrow'
    refine ⟨by simpa using h4, ?_⟩
    rw [General.Sep, List.chain'_map]
    refine chain_of_splits _ fun l₁ l₂ a b hab => ?_
    rw [General.Sep, hab] at h5
    have h5 := (List.chain'_cons.mp (List.chain'_append.mp h5).2.1).1
    rcases a with a | p
    · intro i j k h; simp [renum] at h
    rcases b with b | q
    · intro i j k _ h; simp [renum] at h
    intro i j k e1 e2
    simp only [renum, Sum.inr.injEq, Prod.mk.injEq] at e1 e2
    have hp : p.1 ∈ kept r ys := hvar p (mem_vars_flatten hrow' (by rw [hab]; simp [vars_append, vars]))
    have hq : q.1 ∈ kept r ys := hvar q (mem_vars_flatten hrow' (by rw [hab]; simp [vars_append, vars]))
    have : p.1 = q.1 := (List.idxOf_inj hp hq).mp (e1.1.trans e2.1.symm)
    exact h5 p.1 p.2 q.2 rfl (by rw [this])

theorem refine_letters {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) :
    letters (refRule s X r vs ys).body.flatten = letters r.body.flatten := by
  obtain ⟨_, _, h3⟩ := raw_annot hr hv hk
  have hfl : (refRule s X r vs ys).body.flatten = (rawTpl r vs ys).flatten.map (renum (kept r ys)) :=
    (List.map_flatten ..).symm
  rw [hfl, letters_renum, h3]

/-! ### The refined rule depends only on the types of the yields of the children -/

theorem update_mask {r : Rule A N} {vs : Tup A} {ys ys' : ℕ → Tup A} {X : N}
    (hr : (X, r) ∈ G.rules) (h : ∀ i < r.rank, mask (ys i) = mask (ys' i)) :
    SameMask (join r.rank 0 r.body) (Function.update ys r.rank vs) (Function.update ys' r.rank vs) := by
  intro p hp
  by_cases hpR : p.1 = r.rank
  · rw [hpR, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hpR, Function.update_of_ne hpR]
    exact mask_comp (h _ (G.bound _ _ hr p ((vars_join _ _ p hp).resolve_left hpR))) _

theorem kept_congr {r : Rule A N} {ys ys' : ℕ → Tup A}
    (h : ∀ i < r.rank, ty s (ys i) = ty s (ys' i)) : kept r ys = kept r ys' := by
  refine List.filter_congr fun i hi => ?_
  simp only [decide_eq_decide]
  exact nz_iff_of_ty (h i (List.mem_range.mp hi))

theorem down_gaps {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A} {ys ys' : ℕ → Tup A}
    (h : ∀ i < r.rank, ty s (ys i) = ty s (ys' i)) (i d : ℕ) :
    gaps (down vs r i ys) d = gaps (down vs r i ys') d :=
  gaps_mask (cut_mask i (update_mask hr fun j hj => mask_of_typ (h j hj))) d

theorem eval_ty {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {ys ys' : ℕ → Tup A}
    (h : ∀ i < r.rank, ty s (ys i) = ty s (ys' i)) : ty s (r.eval ys) = ty s (r.eval ys') :=
  rows_typ fun p hp => h _ (G.bound _ _ hr p hp)

theorem symAt_congr {X : N} {vs ws u u' : Tup A} (h : ty s u = ty s u')
    (hg : gaps vs u.length = gaps ws u.length) : symAt s X vs u = symAt s X ws u' := by
  have hl := typ_len h
  unfold symAt
  rw [h, hg, hl]

theorem refine_congr {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A}
    {ys ys' : ℕ → Tup A} (h : ∀ i < r.rank, ty s (ys i) = ty s (ys' i)) :
    refRule s X r vs ys = refRule s X r vs ys' := by
  have hk := kept_congr h
  have hT : rawTpl r vs ys = rawTpl r vs ys' :=
    template_congr _ (update_mask hr fun j hj => mask_of_typ (h j hj))
  have hc : ∀ i < r.rank, symAt s (r.child i) (down vs r i ys) (ys i) =
      symAt s (r.child i) (down vs r i ys') (ys' i) := fun i hi =>
    symAt_congr (h i hi) (down_gaps hr h i _)
  have he : symAt s X vs (r.eval ys) = symAt s X vs (r.eval ys') := symAt_congr (eval_ty hr h) rfl
  unfold refRule
  rw [← hk, hT, he]
  congr 1
  funext n
  split_ifs with hn
  · exact hc _ (kept_lt hn).1
  · rfl

/-! ### Property (∗) -/

theorem kidTr_tr {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {vs : Tup A} {ys : ℕ → Tup A}
    (hk : ∀ i < r.rank, Der G (r.child i) (ys i)) {i : ℕ} (hi : i < r.rank) :
    kidTr r vs ys i = tr (gaps (down vs r i ys) (ys i).length) (ys i) :=
  trace_tr (by rw [down_length hr hi, (hk i hi).length])

/-- Every yield u at a node gives the yield tr_J(u) of its symbol. -/
theorem yield_of_der {X : N} {u : Tup A} (h : Der G X u) : ∀ vs, Ctx G X vs → NZ u →
    Yield (PM G s) (symAt s X vs u) (tr (gaps vs u.length) u) := by
  induction h with
  | @node X r hr ys kids ih =>
    intro vs hv hne
    have hl : vs.length = (r.eval ys).length + 1 := by
      rw [hv.length, (Der.node hr ys kids).length]
    let zs : ℕ → Tup A := fun n => if h : n < (kept r ys).length then
      kidTr r vs ys (kept r ys)[n] else []
    have hz : ∀ (n : ℕ) (h : n < (kept r ys).length), zs n = kidTr r vs ys (kept r ys)[n] :=
      fun n h => by simp [zs, h]
    rw [← trace_tr hl, ← refine_eval (s := s) hr hv.length kids hz]
    refine Yield.node (P := PM G s) ⟨X, r, vs, ys, hr, hv, kids, hne, rfl⟩ zs fun n hn => ?_
    have hn : n < (kept r ys).length := hn
    obtain ⟨h1, h2⟩ := kept_lt hn
    rw [refine_child hn, hz n hn, kidTr_tr hr kids h1]
    exact ih _ h1 _ (.step hv hr h1 ys fun j hj _ => kids j hj) h2

/-- Every yield of a symbol is tr_J(u) for a yield u of the right types. -/
theorem der_of_yield {σ : Symb N S} {x : Tup A} (h : Yield (PM G s) σ x) :
    ∃ u, Der G σ.1 u ∧ ty s u = σ.2.1 ∧ x = tr σ.2.2 u := by
  classical
  induction h with
  | @node σ ρ hρ zs _ ih =>
    obtain ⟨X, r, vs, ys, hr, hv, kids, hne, he⟩ := hρ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have ih' : ∀ (n : ℕ) (h : n < (kept r ys).length), ∃ u, Der G (r.child (kept r ys)[n]) u ∧
        ty s u = ty s (ys (kept r ys)[n]) ∧
        zs n = tr (gaps (down vs r (kept r ys)[n] ys) (ys (kept r ys)[n]).length) u := by
      intro n hn
      have := ih n hn
      rw [refine_child hn] at this
      exact this
    choose U h1 h2 h3 using ih'
    let ys' : ℕ → Tup A := fun i => if h : i ∈ kept r ys then
      U ((kept r ys).idxOf i) (List.idxOf_lt_length_iff.mpr h) else ys i
    have hU : ∀ (n : ℕ) (h : n < (kept r ys).length), ys' (kept r ys)[n] = U n h := by
      intro n hn
      simp only [ys', List.getElem_mem hn, dif_pos, idxOf_kept hn]
    have ht : ∀ i < r.rank, ty s (ys' i) = ty s (ys i) := by
      intro i _
      by_cases hm : i ∈ kept r ys
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
        rw [hU n hn, h2]
      · simp only [ys', hm, dif_neg, not_false_iff]
    have hk : ∀ i < r.rank, Der G (r.child i) (ys' i) := by
      intro i hi
      by_cases hm : i ∈ kept r ys
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
        rw [hU n hn]; exact h1 n hn
      · simp only [ys', hm, dif_neg, not_false_iff]; exact kids i hi
    have hkept := kept_congr ht
    have hD := Der.node hr ys' hk
    refine ⟨r.eval ys', hD, eval_ty hr ht, ?_⟩
    rw [← refine_congr hr ht, refine_eval hr hv.length hk, trace_tr (by rw [hv.length, hD.length])]
    · change _ = tr (gaps vs (r.eval ys).length) _
      rw [typ_len (eval_ty hr ht)]
    · intro n hn
      have hn' : n < (kept r ys).length := by rw [← hkept]; exact hn
      have e : (kept r ys')[n] = (kept r ys)[n] := by simp only [hkept]
      have hi := (kept_lt hn').1
      rw [e, kidTr_tr hr hk hi, h3 n hn', hU n hn', down_gaps hr ht, h2 n hn' |> typ_len]

theorem At.len {σ : Symb N S} {vs u : Tup A} (h : At G s σ vs u) : vs.length = u.length + 1 := by
  rw [h.ctx.length, h.der.length]

/-- Property (∗): the yields of A^{t,J} are the tuples tr_J(u) for the yields u of A of type t. -/
theorem yields_eq {σ : Symb N S} (hσ : σ ∈ VM G s) :
    {x | Yield (PM G s) σ x} = {x | ∃ u, Der G σ.1 u ∧ ty s u = σ.2.1 ∧ x = tr σ.2.2 u} := by
  ext x
  constructor
  · exact der_of_yield
  · rintro ⟨u, h1, h2, rfl⟩
    obtain ⟨vs, u₀, h⟩ := hσ
    have hs := h.sym
    have e1 : ty s u₀ = σ.2.1 := by rw [← hs]; rfl
    have ht : ty s u = ty s u₀ := h2.trans e1.symm
    have hy := yield_of_der (s := s) h1 vs h.ctx ((nz_iff_of_ty ht).mpr h.ne)
    have e : symAt s σ.1 vs u = σ := (symAt_congr ht rfl).trans hs
    have e3 : gaps vs u.length = σ.2.2 := by rw [← e]; rfl
    rwa [e, e3] at hy

theorem yield_exists {σ : Symb N S} (hσ : σ ∈ VM G s) : ∃ x, Yield (PM G s) σ x := by
  obtain ⟨vs, u, h⟩ := hσ
  have := yield_of_der (s := s) h.der vs h.ctx h.ne
  rw [h.sym] at this
  exact ⟨_, this⟩

/-- The heads and the children of the rules in P^M are symbols in V^M. -/
theorem rule_symbols {σ : Symb N S} {ρ : Rule A (Symb N S)} (h : (σ, ρ) ∈ PM G s) :
    σ ∈ VM G s ∧ ∀ n < ρ.rank, ρ.child n ∈ VM G s := by
  obtain ⟨X, r, vs, ys, hr, hv, kids, hne, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨⟨vs, _, hv, .node hr ys kids, rfl, hne⟩, fun n hn => ?_⟩
  have hn : n < (kept r ys).length := hn
  obtain ⟨h1, h2⟩ := kept_lt hn
  rw [refine_child hn]
  exact ⟨_, _, .step hv hr h1 ys fun j hj _ => kids j hj, kids _ h1, rfl, h2⟩

/-! ### Properties (i) and (ii) -/

theorem tr_word {w : List A} (hw : w ≠ []) (J : Finset ℕ) : tr J [w] = [w] := by
  have : w.isEmpty = false := by simpa using hw
  simp [tr, segs, this]

/-- Property (i): G^M generates L∖{λ}. -/
theorem refined_language : langM G s = lang G \ {[]} := by
  ext w
  constructor
  · rintro ⟨σ, _, h1, h2⟩
    obtain ⟨u, h3, _, h4⟩ := der_of_yield h2
    have hl := h3.length
    rw [h1, G.start_fan] at hl
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    by_cases hv : v = []
    · subst hv; simp [tr, segs] at h4
    · rw [tr_word hv] at h4
      obtain rfl := (List.cons.inj h4).1
      rw [h1] at h3
      exact ⟨h3, hv⟩
  · rintro ⟨hw, hw0⟩
    have hw0 : w ≠ [] := hw0
    have hw : Der G G.start [w] := hw
    have hne : NZ [w] := ⟨w, by simp, hw0⟩
    refine ⟨symAt s G.start [[], []] [w], ⟨_, _, .root, hw, rfl, hne⟩, rfl, ?_⟩
    have := yield_of_der (s := s) hw _ .root hne
    rwa [tr_word hw0] at this

/-- Property (i): the rules are good, their rank is at most that of a rule of G, and they
write as many letters as a rule of G. -/
theorem refined_rules {σ : Symb N S} {ρ : Rule A (Symb N S)} (h : (σ, ρ) ∈ PM G s) :
    GoodRule ρ ∧ ∃ X r, (X, r) ∈ G.rules ∧ ρ.rank ≤ r.rank ∧
      letters ρ.body.flatten = letters r.body.flatten := by
  obtain ⟨X, r, vs, ys, hr, hv, kids, hne, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨?_, X, r, hr, kept_length_le r ys, refine_letters hr hv.length kids⟩
  let m : ℕ → ℕ := fun n => if h : n < (kept r ys).length then
    (kidTr r vs ys (kept r ys)[n]).length else 0
  exact (refine_tpl (s := s) (m := m) hr hv.length kids fun n h => by simp [m, h]).rows

/-- At most τ_rule letters. -/
theorem refined_letters {t : ℕ} (hT : ThickLE G t) {σ : Symb N S} {ρ : Rule A (Symb N S)}
    (h : (σ, ρ) ∈ PM G s) : letters ρ.body.flatten ≤ t := by
  obtain ⟨_, X, r, hr, _, h2⟩ := refined_rules h
  rw [h2]; exact (ruleMu_le hT hr).1.trans (ruleMu_le hT hr).2

/-- Property (ii), first part: the yields of a symbol are tuples of nonempty words of
the same type, and one context accepts all of them. -/
theorem symbol_context {σ : Symb N S} (hσ : σ ∈ VM G s) : ∃ (t : List (WithOne S)) (E : Tup A),
    ∀ x, Yield (PM G s) σ x → Pos x ∧ x ≠ [] ∧ ty s x = t ∧ x.length ≤ G.fan σ.1 ∧
      IsContext x.length E ∧ fill E x ∈ lang G := by
  obtain ⟨vs, u₀, h⟩ := hσ
  refine ⟨ty s (trace vs u₀).2, (trace vs u₀).1, fun x hx => ?_⟩
  obtain ⟨u, h1, h2, h3⟩ := der_of_yield hx
  have hs := h.sym
  have e1 : ty s u₀ = σ.2.1 := by rw [← hs]; rfl
  have ht : ty s u = ty s u₀ := h2.trans e1.symm
  have hl : vs.length = u.length + 1 := by rw [h.ctx.length, h1.length]
  have e2 : σ.2.2 = gaps vs u.length := by rw [← hs, typ_len ht]; rfl
  rw [e2, ← trace_tr hl] at h3
  subst h3
  have hw := trace_wf vs u
  have hc : (trace vs u₀).1 = (trace vs u).1 := trace_fst vs (mask_of_typ ht).symm
  refine ⟨hw.ne, (trace_ne_iff hl).mpr ((nz_iff_of_ty ht).mpr h.ne), trace_typ rfl ht, ?_, ?_, ?_⟩
  · rw [← h1.length]; exact trace_length_le _ _
  · rw [hc]; exact ⟨hw.len, hw.inner⟩
  · rw [hc, fill_trace hl]; exact h.ctx.accepts h1

/-- Property (ii): the yields of a symbol are ≡_{L,s}-equivalent. -/
theorem symbol_class {f h : ℕ} (hF : ∀ X, G.fan X ≤ f) (hfh : f ≤ h) (hL : lang G ∈ Promise s h)
    {σ : Symb N S} (hσ : σ ∈ VM G s) {x y : Tup A} (hx : Yield (PM G s) σ x)
    (hy : Yield (PM G s) σ y) : Equiv s (lang G) x y := by
  obtain ⟨t, E, hE⟩ := symbol_context hσ
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hE x hx
  obtain ⟨q1, _, q3, _, _, q6⟩ := hE y hy
  exact equiv_of_shared hL (List.length_pos_iff.mpr p2) (p4.trans ((hF _).trans hfh)) p1 q1
    (p3.trans q3.symm) p5 p6 q6

/-! ### Presentations with good rules -/

theorem der_good (hG : ∀ X r, (X, r) ∈ G.rules → GoodRule r) {X : N} {u : Tup A}
    (h : Der G X u) : Der (goodPart G) X u := by
  induction h with
  | node hr ys _ ih => exact .node (G := goodPart G) ⟨hr, hG _ _ hr⟩ ys ih

theorem ctx_good (hG : ∀ X r, (X, r) ∈ G.rules → GoodRule r) {X : N} {vs : Tup A}
    (h : Ctx G X vs) : Ctx (goodPart G) X vs := by
  induction h with
  | root => exact .root
  | step _ hr hi ys kids ih =>
    exact .step (G := goodPart G) ih ⟨hr, hG _ _ hr⟩ hi ys fun j hj hji => der_good hG (kids j hj hji)

omit [Semigroup S] in
theorem segs_empty : ∀ (k : ℕ) (u : Tup A), segs ∅ k u = u
  | _, [] => rfl
  | k, a :: u => by
    simp only [segs, segs_empty (k+1) u]
    cases u <;> simp

omit [Semigroup S] in
theorem tr_empty {u : Tup A} (h : Pos u) : tr ∅ u = u := by
  rw [tr, segs_empty, List.filter_eq_self]
  intro a ha
  simpa using h a ha

/-- If all rules are good, then always J = ∅ and tr_J(u) = u. -/
theorem good_symbols (hG : ∀ X r, (X, r) ∈ G.rules → GoodRule r) {σ : Symb N S} {vs u : Tup A}
    (h : At G s σ vs u) : σ.2.2 = ∅ ∧ tr σ.2.2 u = u := by
  have h1 := good_context (ctx_good hG h.ctx)
  have hJ : σ.2.2 = ∅ := by
    rw [← h.sym]
    refine Finset.eq_empty_of_forall_not_mem fun j hj => ?_
    have hj : j ∈ gaps vs u.length := hj
    obtain ⟨⟨h2, h3⟩, h4⟩ := mem_gaps.mp hj
    exact inner_comp h1.1 h2 (by rw [h.len]; omega) h4
  exact ⟨hJ, by rw [hJ]; exact tr_empty (good_pos (der_good hG h.der))⟩

/-! ### The number of symbols -/

section Count
variable [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

/-- Each nonterminal gives at most 2^{f-1}(|M|+1)^f symbols. -/
theorem symbol_count {f : ℕ} (hF : ∀ X, G.fan X ≤ f) (X : N) :
    {σ | σ ∈ VM G s ∧ σ.1 = X}.Finite ∧
      {σ | σ ∈ VM G s ∧ σ.1 = X}.ncard ≤ 2^(f-1) * (Fintype.card S + 1)^f := by
  classical
  let d := G.fan X
  let φ : (Fin d → WithOne S) × Finset ℕ → Symb N S := fun p => (X, List.ofFn p.1, p.2)
  let B : Finset ((Fin d → WithOne S) × Finset ℕ) := univ ×ˢ (Finset.Ico 1 d).powerset
  have hsub : {σ | σ ∈ VM G s ∧ σ.1 = X} ⊆ (B.image φ : Finset (Symb N S)) := by
    rintro σ ⟨⟨vs, u, h⟩, rfl⟩
    have hl : u.length = d := h.der.length
    rw [Finset.mem_coe, mem_image]
    refine ⟨(fun i => (ty s u)[i.val]'(by simp [ty, typ, hl]), gaps vs u.length), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_univ _, mem_powerset.mpr ?_⟩
      intro j hj
      have hj : j ∈ gaps vs u.length := hj
      have := (mem_gaps.mp hj).1
      rw [Finset.mem_Ico]; omega
    · have hs := h.sym
      refine Eq.trans ?_ hs
      simp only [φ, symAt, Prod.mk.injEq, true_and, and_true]
      apply List.ext_getElem
      · simp [ty, typ, hl]
      · intro n h1 h2; simp
  refine ⟨(B.image φ).finite_toSet.subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_Finset]
  refine card_image_le.trans ?_
  rw [card_product, card_powerset, Nat.card_Ico, card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card (WithOne S) = Fintype.card S + 1 from Fintype.card_option, mul_comm]
  have hd : d ≤ f := hF X
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) hd)

theorem symbols_finite [Fintype N] : (VM G s).Finite := by
  classical
  have : VM G s = ⋃ X : N, {σ | σ ∈ VM G s ∧ σ.1 = X} := by ext σ; simp
  rw [this]
  exact Set.finite_iUnion fun X =>
    (symbol_count (f := univ.sup G.fan) (fun X => Finset.le_sup (f := G.fan) (mem_univ X)) X).1

end Count

end P13.Printed
