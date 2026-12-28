import P13.GeneralTrace
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! Annotated rules. Deleting the empty components and joining the adjacent ones
turns a rule into a good template: the variables of each child occur once and in
order, no output component is empty, and no two variables of one child are
adjacent. The template depends only on the rule and on which components and which
words around the head are empty. -/
namespace P13.General

open Finset

variable {A N T : Type*} [Monoid T]

/-- The trace of child i, read off the symbols of the sentence. -/
def scanC (i : ℕ) (ζ : ℕ → Tup A) : List (Sym A) → Cut A
  | [] => ([[]], [])
  | Sum.inl a :: l => preC [a] (scanC i ζ l)
  | Sum.inr p :: l => if p.1 = i then add (comp (ζ p.1) p.2) (scanC i ζ l)
      else preC (comp (ζ p.1) p.2) (scanC i ζ l)

/-- The trace of the head. The words around it have index R. -/
def scanP (R : ℕ) (ζ : ℕ → Tup A) : List (Sym A) → Cut A
  | [] => ([[]], [])
  | Sum.inl a :: l => add [a] (scanP R ζ l)
  | Sum.inr p :: l => if p.1 = R then preC (comp (ζ p.1) p.2) (scanP R ζ l)
      else add (comp (ζ p.1) p.2) (scanP R ζ l)

theorem nil_wf : WF (([[]], []) : Cut A) :=
  ⟨rfl, by simp, by intro x hx; simp at hx⟩

theorem scanC_wf (i : ℕ) (ζ : ℕ → Tup A) : ∀ l, WF (scanC i ζ l)
  | [] => nil_wf
  | Sum.inl a :: l => (scanC_wf i ζ l).preC _
  | Sum.inr p :: l => by
    simp only [scanC]
    split_ifs
    · exact (scanC_wf i ζ l).add _
    · exact (scanC_wf i ζ l).preC _

theorem scanP_wf (R : ℕ) (ζ : ℕ → Tup A) : ∀ l, WF (scanP R ζ l)
  | [] => nil_wf
  | Sum.inl a :: l => (scanP_wf R ζ l).add _
  | Sum.inr p :: l => by
    simp only [scanP]
    split_ifs
    · exact (scanP_wf R ζ l).preC _
    · exact (scanP_wf R ζ l).add _

theorem trace_pre (w : List A) {vs : Tup A} (h : vs ≠ []) (y : Tup A) :
    trace (pre w vs) y = preC w (trace vs y) := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs =>
    cases y with
    | nil => rfl
    | cons y ys => simp only [pre, trace, preC_append]

theorem trace_cut (i : ℕ) (ζ : ℕ → Tup A) : ∀ l : List (Sym A),
    trace (cut i ζ l) (((vars l).filter fun p => decide (p.1 = i)).map fun p => comp (ζ p.1) p.2) =
      scanC i ζ l
  | [] => rfl
  | Sum.inl a :: l => by
    simp only [cut, vars, scanC, trace_pre _ (cut_ne_nil i ζ l), trace_cut i ζ l]
  | Sum.inr p :: l => by
    have ih := trace_cut i ζ l
    by_cases hp : p.1 = i
    · simp only [cut, hp, if_true, vars, scanC, List.filter_cons, decide_true, List.map_cons, trace, ih]
      rw [preC_nil ((scanC_wf i ζ l).add _).ne_nil]
    · simp only [cut, hp, if_false, vars, scanC, trace_pre _ (cut_ne_nil i ζ l)]
      simp [hp, ih]

theorem scanP_append {R : ℕ} (ζ : ℕ → Tup A) (m : List (Sym A)) : ∀ row : List (Sym A),
    (∀ p ∈ vars row, p.1 ≠ R) → scanP R ζ (row ++ m) = add (spell ζ row) (scanP R ζ m)
  | [], _ => rfl
  | Sum.inl a :: row, h => by
    have ih := scanP_append ζ m row h
    have e : spell ζ (Sum.inl a :: row) = [a] ++ spell ζ row := rfl
    rw [e, add_append, ← ih]; rfl
  | Sum.inr p :: row, h => by
    have ih := scanP_append ζ m row fun q hq => h q (by simp [vars, hq])
    have hp := h p (by simp [vars])
    simp only [spell, add_append, ← ih, List.cons_append, scanP, hp, if_false]

theorem trace_join (R : ℕ) (ζ : ℕ → Tup A) (rows : List (List (Sym A))) :
    ∀ g, (ζ R).length = g + rows.length + 1 → (∀ p ∈ vars rows.flatten, p.1 ≠ R) →
      trace ((ζ R).drop g) (rows.map (spell ζ)) = scanP R ζ (join R g rows) := by
  induction rows with
  | nil =>
    intro g h _
    have h0 : (ζ R).drop (g+1) = [] := List.drop_eq_nil_of_le (by simp at h; omega)
    rw [comp_drop _ _ (by simp at h; omega), h0]
    simp [trace, join, scanP, preC, pre]
  | cons row rows ih =>
    intro g h hR
    simp only [List.flatten_cons, vars_append, List.mem_append] at hR
    rw [comp_drop _ _ (by simp at h; omega)]
    simp only [List.map_cons, trace, join, scanP, if_true]
    rw [ih (g+1) (by simp at h ⊢; omega) fun p hp => hR p (Or.inr hp),
      scanP_append ζ _ row fun p hp => hR p (Or.inl hp)]

/-- The same emptiness of the values. -/
def SameMask (l : List (Sym A)) (ζ ζ' : ℕ → Tup A) : Prop :=
  ∀ p ∈ vars l, (comp (ζ p.1) p.2).isEmpty = (comp (ζ' p.1) p.2).isEmpty

theorem scanC_alike (i : ℕ) {ζ ζ' : ℕ → Tup A} : ∀ {l : List (Sym A)}, SameMask l ζ ζ' →
    Alike (scanC i ζ l) (scanC i ζ' l)
  | [], _ => ⟨rfl, rfl⟩
  | Sum.inl a :: l, h => (scanC_alike i (l := l) h).preC rfl
  | Sum.inr p :: l, h => by
    have ih := scanC_alike i (l := l) fun q hq => h q (by simp [vars, hq])
    have hp := h p (by simp [vars])
    simp only [scanC]
    split_ifs
    · exact ih.add hp
    · exact ih.preC hp

theorem scanP_alike (R : ℕ) {ζ ζ' : ℕ → Tup A} : ∀ {l : List (Sym A)}, SameMask l ζ ζ' →
    Alike (scanP R ζ l) (scanP R ζ' l)
  | [], _ => ⟨rfl, rfl⟩
  | Sum.inl a :: l, h => (scanP_alike R (l := l) h).add rfl
  | Sum.inr p :: l, h => by
    have ih := scanP_alike R (l := l) fun q hq => h q (by simp [vars, hq])
    have hp := h p (by simp [vars])
    simp only [scanP]
    split_ifs
    · exact ih.preC hp
    · exact ih.add hp

/-- No two variables of one child are adjacent. -/
def Sep (row : List (Sym A)) : Prop :=
  row.Chain' fun a b => ∀ i j k, a = Sum.inr (i, j) → b ≠ Sum.inr (i, k)

def shSym (i : ℕ) : Sym A → Sym A
  | Sum.inl a => Sum.inl a
  | Sum.inr p => if p.1 = i then Sum.inr (p.1, p.2+1) else Sum.inr p

theorem shSym_inr {i : ℕ} {x : Sym A} {j k : ℕ} (h : shSym i x = Sum.inr (j, k)) :
    ∃ k', x = Sum.inr (j, k') := by
  rcases x with a | ⟨j', k'⟩
  · simp [shSym] at h
  · by_cases hj : j' = i
    · simp only [shSym, hj, if_true, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨k', by rw [← h.1, hj]⟩
    · simp only [shSym, hj, if_false, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨k', by rw [← h.1]⟩

theorem Sep.shift {row : List (Sym A)} (h : Sep row) (i : ℕ) : Sep (row.map (shSym i)) := by
  rw [Sep, List.chain'_map]
  refine h.imp fun a b hab j k k' ha hb => ?_
  obtain ⟨_, ha⟩ := shSym_inr ha
  obtain ⟨_, hb⟩ := shSym_inr hb
  exact hab _ _ _ ha hb

theorem spell_shift (i : ℕ) (c : List A) {ξ ξ' : ℕ → Tup A} (h : ∀ j ≠ i, ξ' j = ξ j)
    (hi : ξ' i = c :: ξ i) (row : List (Sym A)) : spell ξ' (row.map (shSym i)) = spell ξ row := by
  induction row with
  | nil => rfl
  | cons x row ih =>
    rcases x with a | ⟨j, k⟩
    · simp only [List.map_cons, shSym, spell, ih]
    · by_cases hj : j = i
      · subst hj
        simp only [List.map_cons, shSym, if_true, spell, ih, hi]
        rfl
      · simp only [List.map_cons, shSym, hj, if_false, spell, ih, h j hj]

theorem vars_shift (i : ℕ) (row : List (Sym A)) : vars (row.map (shSym i)) =
    (vars row).map fun p => if p.1 = i then (p.1, p.2+1) else p := by
  induction row with
  | nil => rfl
  | cons x row ih =>
    rcases x with a | ⟨j, k⟩
    · simpa [shSym, vars] using ih
    · by_cases hj : j = i <;> simp [shSym, vars, hj, ih]

theorem letters_shift (i : ℕ) (row : List (Sym A)) :
    letters (row.map (shSym i)) = letters row := by
  induction row with
  | nil => rfl
  | cons x row ih =>
    rcases x with a | ⟨j, k⟩
    · simp [shSym, letters, ih]
    · by_cases hj : j = i <;> simp [shSym, letters, hj, ih]

theorem filter_shift_self (i : ℕ) (l : List (ℕ × ℕ)) :
    (l.map fun p => if p.1 = i then (p.1, p.2+1) else p).filter (fun p => decide (p.1 = i)) =
      (l.filter fun p => decide (p.1 = i)).map fun p => (p.1, p.2+1) := by
  induction l with
  | nil => rfl
  | cons p l ih => by_cases hp : p.1 = i <;> simp [hp, ih]

theorem filter_shift_other {i j : ℕ} (hj : j ≠ i) (l : List (ℕ × ℕ)) :
    (l.map fun p => if p.1 = i then (p.1, p.2+1) else p).filter (fun p => decide (p.1 = j)) =
      l.filter fun p => decide (p.1 = j) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.1 = i
    · have : ¬ p.1 = j := by omega
      simp [hp, ih, hj.symm]
    · by_cases hq : p.1 = j <;> simp [hp, hq, ih, hj]

/-- What the template has to satisfy for one valuation. -/
structure Fit (R : ℕ) (ζ : ℕ → Tup A) (l : List (Sym A)) (ρ : List (List (Sym A))) : Prop where
  val : ρ.map (spell fun i => (scanC i ζ l).2) = (scanP R ζ l).2
  ord : ∀ i ≠ R, (vars ρ.flatten).filter (fun p => decide (p.1 = i)) =
    (List.range (scanC i ζ l).2.length).map fun j => (i, j)
  own : ∀ p ∈ vars ρ.flatten, p.1 ≠ R
  lets : letters ρ.flatten = letters l
  rows : ∀ row ∈ ρ, row ≠ [] ∧ Sep row
  start : Starts (scanP R ζ l) → ∃ x row rows, ρ = (x :: row) :: rows ∧
    ((∃ a, x = Sum.inl a ∧ ∀ i ≠ R, ¬ Starts (scanC i ζ l)) ∨
      ∃ i ≠ R, x = Sum.inr (i, 0) ∧ Starts (scanC i ζ l) ∧
        ∀ j ≠ R, Starts (scanC j ζ l) → j = i)
  child : ∀ i ≠ R, Starts (scanC i ζ l) → Starts (scanP R ζ l)

theorem Fit.pass {R : ℕ} {ζ : ℕ → Tup A} {l l' : List (Sym A)} {ρ : List (List (Sym A))}
    (h : Fit R ζ l ρ) (hP : scanP R ζ l' = scanP R ζ l) (hC : ∀ i ≠ R, scanC i ζ l' = scanC i ζ l)
    (hl : letters l' = letters l) : Fit R ζ l' ρ := by
  refine ⟨?_, fun i hi => by rw [h.ord i hi, hC i hi], h.own, by rw [h.lets, hl], h.rows, ?_, ?_⟩
  · rw [hP, ← h.val]
    refine List.map_congr_left fun row hrow => spell_congr fun p hp => ?_
    have : p ∈ vars ρ.flatten := by
      obtain ⟨a, b, hab⟩ := List.append_of_mem hrow
      rw [hab]; simp [vars_append, hp]
    rw [hC _ (h.own p this)]
  · rw [hP]
    intro hs
    obtain ⟨x, row, rows, h1, h2⟩ := h.start hs
    refine ⟨x, row, rows, h1, h2.imp ?_ ?_⟩
    · rintro ⟨a, ha, h3⟩
      exact ⟨a, ha, fun i hi => by rw [hC i hi]; exact h3 i hi⟩
    · rintro ⟨i, hi, hx, h4, h3⟩
      exact ⟨i, hi, hx, by rw [hC i hi]; exact h4, fun j hj => by rw [hC j hj]; exact h3 j hj⟩
  · intro i hi hs
    rw [hC i hi] at hs
    rw [hP]; exact h.child i hi hs

/-! ### The template by a recursion

One pass from the right: components and words with empty value are left out, the words around
the head cut the rows, and a component of a child that is followed at once by a component of
the same child is merged with it. The recursion looks only at the set of empty components. -/

/-- Does an output component start here? -/
def headOn (R : ℕ) (e : ℕ × ℕ → Bool) : List (Sym A) → Bool
  | [] => false
  | Sum.inl _ :: _ => true
  | Sum.inr p :: l => if p.1 = R then e p && headOn R e l else !e p || headOn R e l

/-- Does a component of child i start here? -/
def childOn (i : ℕ) (e : ℕ × ℕ → Bool) : List (Sym A) → Bool
  | [] => false
  | Sum.inl _ :: _ => false
  | Sum.inr p :: l => if e p then childOn i e l else decide (p.1 = i)

/-- Put a symbol in front of the first row, or in a new row. -/
def putSym (b : Bool) (x : Sym A) : List (List (Sym A)) → List (List (Sym A))
  | row :: rows => if b then (x :: row) :: rows else [x] :: row :: rows
  | [] => [[x]]

/-- The template of an annotated rule. The words around the head have index R. -/
def template (R : ℕ) (e : ℕ × ℕ → Bool) : List (Sym A) → List (List (Sym A))
  | [] => []
  | Sum.inl a :: l => putSym (headOn R e l) (Sum.inl a) (template R e l)
  | Sum.inr p :: l =>
    if e p || decide (p.1 = R) || childOn p.1 e l then template R e l
    else putSym (headOn R e l) (Sum.inr (p.1, 0)) ((template R e l).map (List.map (shSym p.1)))

/-- The empty components. -/
def emp (ζ : ℕ → Tup A) (p : ℕ × ℕ) : Bool := (comp (ζ p.1) p.2).isEmpty

theorem headOn_iff (R : ℕ) (ζ : ℕ → Tup A) : ∀ l : List (Sym A),
    headOn R (emp ζ) l = true ↔ Starts (scanP R ζ l)
  | [] => by
    simp only [headOn, scanP, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, h⟩; simp at h
  | Sum.inl a :: l => by
    simp only [headOn, true_iff]
    exact starts_add (List.cons_ne_nil a []) _
  | Sum.inr p :: l => by
    have ih := headOn_iff R ζ l
    by_cases hR : p.1 = R <;> by_cases h0 : comp (ζ p.1) p.2 = []
    · have he : emp ζ p = true := by simp [emp, h0]
      rw [hR] at h0
      simp only [headOn, scanP, hR, if_true, he, h0, Bool.true_and]
      rw [preC_nil (scanP_wf _ ζ l).ne_nil]; exact ih
    · have he : emp ζ p = false := by simpa [emp] using h0
      simp only [headOn, scanP, hR, if_true, he, Bool.false_and, Bool.false_eq_true, false_iff]
      exact not_starts_pre (by rw [← hR]; exact h0) _
    · have he : emp ζ p = true := by simp [emp, h0]
      simp only [headOn, scanP, hR, if_false, he, h0, Bool.not_true, Bool.false_or, add]
      exact ih
    · have he : emp ζ p = false := by simpa [emp] using h0
      simp only [headOn, scanP, hR, if_false, he, Bool.not_false, Bool.true_or, true_iff]
      exact starts_add h0 _

theorem childOn_iff (i : ℕ) (ζ : ℕ → Tup A) : ∀ l : List (Sym A),
    childOn i (emp ζ) l = true ↔ Starts (scanC i ζ l)
  | [] => by
    simp only [childOn, scanC, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, h⟩; simp at h
  | Sum.inl a :: l => by
    simp only [childOn, Bool.false_eq_true, false_iff]
    exact not_starts_pre (List.cons_ne_nil a []) _
  | Sum.inr p :: l => by
    have ih := childOn_iff i ζ l
    by_cases h0 : comp (ζ p.1) p.2 = []
    · have he : emp ζ p = true := by simp [emp, h0]
      simp only [childOn, scanC, he, if_true, h0]
      split_ifs
      · exact ih
      · rw [preC_nil (scanC_wf _ ζ l).ne_nil]; exact ih
    · have he : emp ζ p = false := by simpa [emp] using h0
      simp only [childOn, scanC, he, Bool.false_eq_true, if_false, decide_eq_true_eq]
      split_ifs with hi
      · exact ⟨fun _ => starts_add h0 _, fun _ => hi⟩
      · exact ⟨fun h => (hi h).elim, fun h => (not_starts_pre h0 _ h).elim⟩

/-- The template fits every valuation with the same empty components. -/
theorem template_fits (R : ℕ) (ζ₀ : ℕ → Tup A) : ∀ l : List (Sym A),
    ∃ ρ : List (List (Sym A)), template R (emp ζ₀) l = ρ ∧ ∀ ζ, SameMask l ζ₀ ζ → Fit R ζ l ρ
  | [] => ⟨[], rfl, fun ζ _ => ⟨rfl, by simp [vars, scanC], by simp [vars], rfl, by simp,
      by rintro ⟨_, _, _, h⟩; simp [scanP] at h, by rintro _ _ ⟨_, _, _, h⟩; simp [scanC] at h⟩⟩
  | Sum.inl a :: l => by
    obtain ⟨ρ, hT, hρ⟩ := template_fits R ζ₀ l
    have hns : ∀ ζ i, ¬ Starts (scanC i ζ (Sum.inl a :: l)) := fun ζ i =>
      not_starts_pre (List.cons_ne_nil a []) _
    by_cases hs : Starts (scanP R ζ₀ l)
    · obtain ⟨x, row, rows, rfl, _⟩ := (hρ ζ₀ fun _ _ => rfl).start hs
      refine ⟨(Sum.inl a :: x :: row) :: rows, by
        simp only [template, hT, putSym, (headOn_iff R ζ₀ l).mpr hs, if_true], fun ζ hζ => ?_⟩
      have h := hρ ζ hζ
      obtain ⟨E, z, zs, hz⟩ := (scanP_alike R (l := l) hζ).starts hs
      have hv := h.val
      rw [hz, List.map_cons, List.cons.injEq] at hv
      refine ⟨?_, h.ord, h.own, ?_, ?_, fun _ => ⟨_, _, _, rfl, Or.inl ⟨a, rfl, fun i _ => hns ζ i⟩⟩,
        fun i _ hc => (hns ζ i hc).elim⟩
      · simp only [scanP, hz, add_starts, List.map_cons, List.cons.injEq]
        exact ⟨congrArg (a :: ·) hv.1, hv.2⟩
      · have := h.lets
        simp only [List.flatten_cons, List.cons_append, letters] at this ⊢
        rw [← this]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨by simp, ?_⟩
          have := (h.rows (x :: row) (by simp)).2
          exact List.chain'_cons.mpr ⟨fun _ _ _ h => by simp at h, this⟩
        · exact h.rows r (by simp [hr])
    · have hs₀ : headOn R (emp ζ₀) l = false := by
        rw [Bool.eq_false_iff]; exact fun h => hs ((headOn_iff R ζ₀ l).mp h)
      refine ⟨[Sum.inl a] :: ρ, by
        cases ρ <;> simp [template, hT, putSym, hs₀], fun ζ hζ => ?_⟩
      have h := hρ ζ hζ
      have hs' : ¬ Starts (scanP R ζ l) := fun h' => hs ((scanP_alike R (l := l) hζ).symm.starts h')
      refine ⟨?_, h.ord, h.own, ?_, ?_, fun _ => ⟨_, _, _, rfl, Or.inl ⟨a, rfl, fun i _ => hns ζ i⟩⟩,
        fun i _ hc => (hns ζ i hc).elim⟩
      · simp only [scanP, add_new _ _ hs', List.map_cons]
        exact congrArg ([a] :: ·) h.val
      · simpa only [List.flatten_cons, List.singleton_append, letters, Nat.add_right_cancel_iff]
          using h.lets
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨by simp, List.chain'_singleton _⟩
        · exact h.rows r hr
  | Sum.inr (i, k) :: l => by
    obtain ⟨ρ, hT, hρ⟩ := template_fits R ζ₀ l
    have tl : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ → SameMask l ζ₀ ζ :=
      fun h q hq => h q (by simp [vars, hq])
    have hd : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ →
        (comp (ζ₀ i) k).isEmpty = (comp (ζ i) k).isEmpty :=
      fun h => h (i, k) (by simp [vars])
    by_cases h0 : comp (ζ₀ i) k = []
    · -- an empty component or an empty word around
      refine ⟨ρ, by simp [template, emp, h0, hT], fun ζ hζ => (hρ ζ (tl hζ)).pass ?_ ?_ rfl⟩ <;>
        have hc : comp (ζ i) k = [] := by
          have := hd hζ
          rw [h0] at this
          exact List.isEmpty_iff.mp this.symm
      · simp only [scanP, hc]
        split_ifs
        · exact preC_nil (scanP_wf R ζ l).ne_nil
        · rfl
      · intro j _
        simp only [scanC, hc]
        split_ifs
        · rfl
        · exact preC_nil (scanC_wf j ζ l).ne_nil
    have hne : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ → comp (ζ i) k ≠ [] := by
      intro ζ hζ hc
      have := hd hζ
      rw [hc] at this
      exact h0 (List.isEmpty_iff.mp this)
    by_cases hiR : i = R
    · -- a word around the head
      refine ⟨ρ, by simp [template, hiR, hT], fun ζ hζ => ?_⟩
      have h := hρ ζ (tl hζ)
      have eP : scanP R ζ (Sum.inr (i, k) :: l) = preC (comp (ζ i) k) (scanP R ζ l) := by
        simp [scanP, hiR]
      have eC : ∀ j ≠ R, scanC j ζ (Sum.inr (i, k) :: l) = preC (comp (ζ i) k) (scanC j ζ l) := by
        intro j hj
        simp [scanC, show ¬ i = j by omega]
      refine ⟨?_, fun j hj => by rw [eC j hj]; exact h.ord j hj, h.own, h.lets, h.rows, ?_, ?_⟩
      · rw [eP]
        change _ = (scanP R ζ l).2
        rw [← h.val]
        refine List.map_congr_left fun row hrow => spell_congr fun p hp => ?_
        have : p ∈ vars ρ.flatten := by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hrow
          rw [hab]; simp [vars_append, hp]
        rw [eC _ (h.own p this)]; rfl
      · rw [eP]; intro hs; exact (not_starts_pre (hne hζ) _ hs).elim
      · intro j hj hs
        rw [eC j hj] at hs
        exact (not_starts_pre (hne hζ) _ hs).elim
    -- a nonempty component of a child
    have eP : ∀ ζ : ℕ → Tup A, scanP R ζ (Sum.inr (i, k) :: l) =
        add (comp (ζ i) k) (scanP R ζ l) := fun ζ => by simp [scanP, hiR]
    have eI : ∀ ζ : ℕ → Tup A, scanC i ζ (Sum.inr (i, k) :: l) =
        add (comp (ζ i) k) (scanC i ζ l) := fun ζ => by simp [scanC]
    have eC : ∀ (ζ : ℕ → Tup A), ∀ j ≠ i, scanC j ζ (Sum.inr (i, k) :: l) =
        preC (comp (ζ i) k) (scanC j ζ l) := fun ζ j hj => by simp [scanC, hj.symm]
    have honly : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ → ∀ j ≠ R,
        Starts (scanC j ζ (Sum.inr (i, k) :: l)) → j = i := by
      intro ζ hζ j _ hs
      by_contra hj
      rw [eC ζ j hj] at hs
      exact not_starts_pre (hne hζ) _ hs
    by_cases hsC : Starts (scanC i ζ₀ l)
    · -- it is joined to the next component of the child
      have h₀ := hρ ζ₀ fun _ _ => rfl
      have hsP := h₀.child i hiR hsC
      obtain ⟨x, row, rows, rfl, hx⟩ := h₀.start hsP
      obtain rfl : x = Sum.inr (i, 0) := by
        rcases hx with ⟨a, _, hx⟩ | ⟨j, _, hx, _, hj⟩
        · exact (hx i hiR hsC).elim
        · rw [hx, hj i hiR hsC]
      refine ⟨(Sum.inr (i, 0) :: row) :: rows, by
        simp [template, (childOn_iff i ζ₀ l).mpr hsC, hT], fun ζ hζ => ?_⟩
      have h := hρ ζ (tl hζ)
      obtain ⟨E, z, zs, hz⟩ := (scanP_alike R (l := l) (tl hζ)).starts hsP
      obtain ⟨F, u, us, hu⟩ := (scanC_alike i (l := l) (tl hζ)).starts hsC
      obtain ⟨a, c, hc⟩ := List.exists_cons_of_ne_nil (hne hζ)
      have hv := h.val
      rw [hz, List.map_cons, List.cons.injEq] at hv
      have hord := h.ord i hiR
      -- the first variable of the child does not occur again
      have hnot : (i, 0) ∉ vars (row ++ rows.flatten) := by
        intro hm
        have h1 : (vars ((Sum.inr (i, 0) :: row) :: rows).flatten).filter
            (fun p => decide (p.1 = i)) = (i, 0) ::
              (vars (row ++ rows.flatten)).filter (fun p => decide (p.1 = i)) := by
          simp [vars]
        have h2 : ((List.range (scanC i ζ l).2.length).map fun j => (i, j)).Nodup :=
          List.nodup_range.map fun a b h => (Prod.mk.inj h).2
        rw [← hord, h1, List.nodup_cons] at h2
        exact h2.1 (List.mem_filter.mpr ⟨hm, by simp⟩)
      have hsame : ∀ p ∈ vars (row ++ rows.flatten),
          comp (scanC p.1 ζ (Sum.inr (i, k) :: l)).2 p.2 = comp (scanC p.1 ζ l).2 p.2 := by
        rintro ⟨j, k'⟩ hp
        by_cases hj : j = i
        · subst hj
          cases k' with
          | zero => exact (hnot hp).elim
          | succ k' => simp only [eI, hu, hc, add_starts]; rfl
        · simp only [eC ζ j hj]; rfl
      have hsp : ∀ m : List (Sym A), (∀ p ∈ vars m, p ∈ vars (row ++ rows.flatten)) →
          spell (fun j => (scanC j ζ (Sum.inr (i, k) :: l)).2) m =
            spell (fun j => (scanC j ζ l).2) m := by
        intro m
        induction m with
        | nil => intro _; rfl
        | cons y m ih =>
          intro hm
          rcases y with b | p
          · simp only [spell]; rw [ih hm]
          · simp only [spell]
            rw [ih fun q hq => hm q (by simp [vars, hq]), hsame p (hm p (by simp [vars]))]
      refine ⟨?_, ?_, h.own, h.lets, h.rows, fun _ => ⟨_, _, _, rfl,
        Or.inr ⟨i, hiR, rfl, by rw [eI]; exact starts_add (hne hζ) _, honly hζ⟩⟩, fun _ _ _ => by rw [eP]; exact starts_add (hne hζ) _⟩
      · rw [eP, hz, hc, add_starts, List.map_cons, List.cons.injEq]
        constructor
        · have h1 : comp (scanC i ζ l).2 0 = u := by rw [hu]; rfl
          have h2 : comp (scanC i ζ (Sum.inr (i, k) :: l)).2 0 = (a :: c) ++ u := by
            rw [eI, hu, hc, add_starts]; rfl
          have h3 := hv.1
          simp only [spell, h1] at h3
          simp only [spell, h2]
          rw [hsp row fun p hp => by simp [vars_append, hp], ← h3]; simp
        · rw [← hv.2]
          refine List.map_congr_left fun m hm => hsp m fun p hp => ?_
          obtain ⟨m₁, m₂, hab⟩ := List.append_of_mem hm
          rw [hab]; simp [vars_append, hp]
      · intro j hj
        by_cases hji : j = i
        · subst hji
          rw [hord, eI, hu, hc, add_starts]; simp
        · rw [h.ord j hj, eC ζ j hji]; rfl
    · -- a new component of the child
      have hc₀ : childOn i (emp ζ₀) l = false := by
        rw [Bool.eq_false_iff]; exact fun h => hsC ((childOn_iff i ζ₀ l).mp h)
      have he₀ : emp ζ₀ (i, k) = false := by simpa [emp] using h0
      have key : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ →
          (scanC i ζ (Sum.inr (i, k) :: l)).2 = comp (ζ i) k :: (scanC i ζ l).2 := by
        intro ζ hζ
        obtain ⟨a, c, hc⟩ := List.exists_cons_of_ne_nil (hne hζ)
        have hn : ¬ Starts (scanC i ζ l) := fun h' =>
          hsC ((scanC_alike i (l := l) (tl hζ)).symm.starts h')
        rw [eI, hc, add_new _ _ hn]
      have hshift : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ → ∀ m : List (Sym A),
          spell (fun j => (scanC j ζ (Sum.inr (i, k) :: l)).2) (m.map (shSym i)) =
            spell (fun j => (scanC j ζ l).2) m := fun {ζ} hζ m =>
        spell_shift i (comp (ζ i) k) (fun j hj => by simp only [eC ζ j hj]; rfl) (key hζ) m
      have hordN : ∀ {ζ}, SameMask (Sum.inr (i, k) :: l) ζ₀ ζ → ∀ j ≠ R,
          ((i, 0) :: vars (ρ.flatten.map (shSym i))).filter (fun p => decide (p.1 = j)) =
            (List.range (scanC j ζ (Sum.inr (i, k) :: l)).2.length).map fun k' => (j, k') := by
        intro ζ hζ j hj
        have h := (hρ ζ (tl hζ)).ord j hj
        rw [vars_shift]
        by_cases hji : j = i
        · subst hji
          rw [key hζ, List.length_cons, List.range_succ_eq_map, List.filter_cons]
          simp only [decide_true, if_true, List.map_cons, List.cons.injEq, true_and]
          rw [filter_shift_self, h, List.map_map, List.map_map]; rfl
        · rw [List.filter_cons, if_neg (by simpa using fun e : i = j => hji e.symm),
            filter_shift_other hji, h, eC ζ j hji]; rfl
      have hownN : ∀ p ∈ (i, 0) :: vars (ρ.flatten.map (shSym i)), p.1 ≠ R := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hiR
        · rw [vars_shift] at hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have := (hρ ζ₀ fun _ _ => rfl).own q hq
          by_cases hqi : q.1 = i <;> simpa [hqi] using this
      by_cases hsP : Starts (scanP R ζ₀ l)
      · obtain ⟨x, row, rows, rfl, hx⟩ := (hρ ζ₀ fun _ _ => rfl).start hsP
        have efl : ((Sum.inr (i, 0) :: (x :: row).map (shSym i)) ::
            rows.map (List.map (shSym i))).flatten =
              Sum.inr (i, 0) :: (((x :: row) :: rows).flatten.map (shSym i)) := by
          simp [List.map_flatten]
        refine ⟨(Sum.inr (i, 0) :: (x :: row).map (shSym i)) :: rows.map (List.map (shSym i)), by
          simp [template, hc₀, he₀, hiR, hT, putSym, (headOn_iff R ζ₀ l).mpr hsP], fun ζ hζ => ?_⟩
        have h := hρ ζ (tl hζ)
        obtain ⟨E, z, zs, hz⟩ := (scanP_alike R (l := l) (tl hζ)).starts hsP
        obtain ⟨a, c, hc⟩ := List.exists_cons_of_ne_nil (hne hζ)
        have hv := h.val
        rw [hz, List.map_cons, List.cons.injEq] at hv
        refine ⟨?_, fun j hj => by rw [efl]; exact hordN hζ j hj, by rw [efl]; exact hownN,
          by rw [efl]; simp only [letters, letters_shift]; exact h.lets, ?_, fun _ => ⟨_, _, _, rfl,
          Or.inr ⟨i, hiR, rfl, by rw [eI]; exact starts_add (hne hζ) _, honly hζ⟩⟩, fun _ _ _ => by rw [eP]; exact starts_add (hne hζ) _⟩
        · rw [eP, hz, hc, add_starts, List.map_cons, List.cons.injEq]
          constructor
          · have h1 : comp (scanC i ζ (Sum.inr (i, k) :: l)).2 0 = a :: c := by
              rw [key hζ, hc]; rfl
            simp only [spell, h1]
            rw [hshift hζ, hv.1]
          · rw [List.map_map, ← hv.2]
            exact List.map_congr_left fun m _ => hshift hζ m
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · refine ⟨by simp, ?_⟩
            have h1 := (h.rows (x :: row) (by simp)).2.shift i
            rw [List.map_cons] at h1 ⊢
            refine List.chain'_cons.mpr ⟨?_, h1⟩
            intro j k₁ k₂ e1 e2
            obtain ⟨k₃, e2⟩ := shSym_inr e2
            simp only [Sum.inr.injEq, Prod.mk.injEq] at e1
            rcases hx with ⟨b, hb, _⟩ | ⟨j', hj', hb, hb', _⟩
            · rw [hb] at e2; simp at e2
            · -- otherwise the child would start here
              rw [hb] at e2
              simp only [Sum.inr.injEq, Prod.mk.injEq] at e2
              rw [e1.1, ← e2.1] at hsC
              exact hsC hb'
          · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
            have := h.rows m (by simp [hm])
            exact ⟨by simpa using this.1, this.2.shift i⟩
      · have efl : ([Sum.inr (i, 0)] :: ρ.map (List.map (shSym i))).flatten =
            Sum.inr (i, 0) :: (ρ.flatten.map (shSym i)) := by simp [List.map_flatten]
        have hs₀ : headOn R (emp ζ₀) l = false := by
          rw [Bool.eq_false_iff]; exact fun h => hsP ((headOn_iff R ζ₀ l).mp h)
        refine ⟨[Sum.inr (i, 0)] :: ρ.map (List.map (shSym i)), by
          cases ρ <;> simp [template, hc₀, he₀, hiR, hT, putSym, hs₀], fun ζ hζ => ?_⟩
        have h := hρ ζ (tl hζ)
        have hn : ¬ Starts (scanP R ζ l) := fun h' =>
          hsP ((scanP_alike R (l := l) (tl hζ)).symm.starts h')
        obtain ⟨a, c, hc⟩ := List.exists_cons_of_ne_nil (hne hζ)
        refine ⟨?_, fun j hj => by rw [efl]; exact hordN hζ j hj, by rw [efl]; exact hownN,
          by rw [efl]; simp only [letters, letters_shift]; exact h.lets, ?_, fun _ => ⟨_, _, _, rfl,
          Or.inr ⟨i, hiR, rfl, by rw [eI]; exact starts_add (hne hζ) _, honly hζ⟩⟩, fun _ _ _ => by rw [eP]; exact starts_add (hne hζ) _⟩
        · rw [eP, hc, add_new _ _ hn, List.map_cons, List.cons.injEq]
          constructor
          · have h1 : comp (scanC i ζ (Sum.inr (i, k) :: l)).2 0 = a :: c := by
              rw [key hζ, hc]; rfl
            simp only [spell, h1]; simp
          · rw [List.map_map, ← h.val]
            exact List.map_congr_left fun m _ => hshift hζ m
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨by simp, List.chain'_singleton _⟩
          · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
            have := h.rows m hm
            exact ⟨by simpa using this.1, this.2.shift i⟩

theorem template_fit (R : ℕ) {ζ₀ ζ : ℕ → Tup A} {l : List (Sym A)} (h : SameMask l ζ₀ ζ) :
    Fit R ζ l (template R (emp ζ₀) l) := by
  obtain ⟨ρ, hT, hρ⟩ := template_fits R ζ₀ l
  rw [hT]; exact hρ ζ h

theorem exists_template (R : ℕ) (ζ₀ : ℕ → Tup A) (l : List (Sym A)) :
    ∃ ρ : List (List (Sym A)), ∀ ζ, SameMask l ζ₀ ζ → Fit R ζ l ρ :=
  ⟨_, fun _ h => template_fit R h⟩

/-- The template depends on the components only through their emptiness. -/
theorem template_congr (R : ℕ) {ζ ζ' : ℕ → Tup A} : ∀ {l : List (Sym A)}, SameMask l ζ ζ' →
    template R (emp ζ) l = template R (emp ζ') l
  | [], _ => rfl
  | Sum.inl a :: l, h => by
    have h1 : headOn R (emp ζ) l = headOn R (emp ζ') l := by
      rw [Bool.eq_iff_iff, headOn_iff, headOn_iff]
      exact ⟨(scanP_alike R (l := l) h).starts, (scanP_alike R (l := l) h).symm.starts⟩
    simp only [template, h1, template_congr R (l := l) h]
  | Sum.inr p :: l, h => by
    have ht : SameMask l ζ ζ' := fun q hq => h q (by simp [vars, hq])
    have hp : emp ζ p = emp ζ' p := h p (by simp [vars])
    have h1 : headOn R (emp ζ) l = headOn R (emp ζ') l := by
      rw [Bool.eq_iff_iff, headOn_iff, headOn_iff]
      exact ⟨(scanP_alike R (l := l) ht).starts, (scanP_alike R (l := l) ht).symm.starts⟩
    have h2 : childOn p.1 (emp ζ) l = childOn p.1 (emp ζ') l := by
      rw [Bool.eq_iff_iff, childOn_iff, childOn_iff]
      exact ⟨(scanC_alike p.1 (l := l) ht).starts, (scanC_alike p.1 (l := l) ht).symm.starts⟩
    simp only [template, h1, h2, hp, template_congr R (l := l) ht]

end P13.General
