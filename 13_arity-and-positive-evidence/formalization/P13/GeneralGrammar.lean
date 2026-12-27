import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Definition 2.2 and Lemma 2.4 of the edition of 28 December 2026 for
arbitrary MCFGs. Components may be empty and rules need not be good. A tuple is
a list of words. The variable x_{i,j} is the pair (i,j), counted from zero. -/
namespace P13.General

open Finset

abbrev Sym (A : Type*) := A ⊕ (ℕ × ℕ)
abbrev Tup (A : Type*) := List (List A)

variable {A N : Type*}

def vars : List (Sym A) → List (ℕ × ℕ)
  | [] => []
  | Sum.inl _ :: l => vars l
  | Sum.inr p :: l => p :: vars l

/-- Number of letters written. -/
def letters : List (Sym A) → ℕ
  | [] => 0
  | Sum.inl _ :: l => letters l + 1
  | Sum.inr _ :: l => letters l

/-- Component j of a tuple. -/
def comp (y : Tup A) (j : ℕ) : List A := (y[j]?).getD []

def total (y : Tup A) : ℕ := (y.map List.length).sum

def spell (ys : ℕ → Tup A) : List (Sym A) → List A
  | [] => []
  | Sum.inl a :: l => a :: spell ys l
  | Sum.inr p :: l => comp (ys p.1) p.2 ++ spell ys l

theorem vars_append (l m : List (Sym A)) : vars (l ++ m) = vars l ++ vars m := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [vars, ih]

theorem letters_append (l m : List (Sym A)) : letters (l ++ m) = letters l + letters m := by
  induction l with
  | nil => simp [letters]
  | cons a l ih =>
    cases a <;> simp only [List.cons_append, letters, ih]
    omega

theorem spell_append (ys : ℕ → Tup A) (l m : List (Sym A)) :
    spell ys (l ++ m) = spell ys l ++ spell ys m := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [spell, ih]

structure Rule (A N : Type*) where
  rank : ℕ
  child : ℕ → N
  body : List (List (Sym A))

def Rule.eval (r : Rule A N) (ys : ℕ → Tup A) : Tup A := r.body.map (spell ys)

/-- An MCFG in the sense of Definition 2.2. The condition `ordered` says that the
variables of each child occur exactly once each and in order. -/
structure Grammar (A N : Type*) where
  fan : N → ℕ
  fan_pos : ∀ X, 0 < fan X
  start : N
  start_fan : fan start = 1
  rules : Set (N × Rule A N)
  rows : ∀ X r, (X, r) ∈ rules → r.body.length = fan X
  bound : ∀ X r, (X, r) ∈ rules → ∀ p ∈ vars r.body.flatten, p.1 < r.rank
  ordered : ∀ X r, (X, r) ∈ rules → ∀ i < r.rank,
    (vars r.body.flatten).filter (fun p => decide (p.1 = i)) =
      (List.range (fan (r.child i))).map (fun j => (i, j))

variable (G : Grammar A N)

/-- The yields of the nonterminals. -/
inductive Der : N → Tup A → Prop
  | node {X : N} {r : Rule A N} (h : (X, r) ∈ G.rules) (ys : ℕ → Tup A)
      (kids : ∀ i < r.rank, Der (r.child i) (ys i)) : Der X (r.eval ys)

def lang : Set (List A) := {w | Der G G.start [w]}

variable {G}

theorem Der.length {X : N} {y : Tup A} (h : Der G X y) : y.length = G.fan X := by
  cases h with
  | node h ys kids => simp [Rule.eval, G.rows _ _ h]

/-- v₀y₁v₁⋯y_dv_d. -/
def fill : Tup A → Tup A → List A
  | v :: vs, y :: ys => v ++ y ++ fill vs ys
  | v :: _, [] => v
  | [], _ => []

def pre (w : List A) : Tup A → Tup A
  | [] => [w]
  | v :: vs => (w ++ v) :: vs

/-- Cut a row at the variables of child i, with the other children filled in. -/
def cut (i : ℕ) (ys : ℕ → Tup A) : List (Sym A) → Tup A
  | [] => [[]]
  | Sum.inl a :: l => pre [a] (cut i ys l)
  | Sum.inr p :: l => if p.1 = i then [] :: cut i ys l else pre (comp (ys p.1) p.2) (cut i ys l)

theorem cut_ne_nil (i : ℕ) (ys : ℕ → Tup A) (l : List (Sym A)) : cut i ys l ≠ [] := by
  cases l with
  | nil => simp [cut]
  | cons a l =>
    cases a with
    | inl a => cases h : cut i ys l <;> simp [cut, pre, h]
    | inr p =>
      by_cases hp : p.1 = i
      · simp [cut, hp]
      · cases h : cut i ys l <;> simp [cut, pre, h, hp]

theorem fill_pre (w : List A) {vs : Tup A} (h : vs ≠ []) (y : Tup A) :
    fill (pre w vs) y = w ++ fill vs y := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs => cases y <;> simp [pre, fill]

theorem pre_length (w : List A) {vs : Tup A} (h : vs ≠ []) : (pre w vs).length = vs.length := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs => simp [pre]

theorem cut_length (i : ℕ) (ys : ℕ → Tup A) (l : List (Sym A)) :
    (cut i ys l).length = ((vars l).filter (fun p => decide (p.1 = i))).length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a => simp only [cut, vars, pre_length _ (cut_ne_nil i ys l), ih]
    | inr p =>
      by_cases hp : p.1 = i
      · simp [cut, vars, hp, ih]
      · simp only [cut, vars, hp, if_false, pre_length _ (cut_ne_nil i ys l), ih]
        simp [hp]

theorem fill_cut (i : ℕ) (ys : ℕ → Tup A) (y : Tup A) (l : List (Sym A)) :
    fill (cut i ys l) (((vars l).filter (fun p => decide (p.1 = i))).map fun p => comp y p.2) =
      spell (Function.update ys i y) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a => simp only [cut, vars, fill_pre _ (cut_ne_nil i ys l), ih, spell]; rfl
    | inr p =>
      by_cases hp : p.1 = i
      · have e : comp (Function.update ys i y p.1) p.2 = comp y p.2 := by
          rw [hp, Function.update_self]
        simp only [spell, e]
        simp [cut, vars, hp, fill, ih]
      · simp only [cut, vars, hp, if_false, spell, Function.update_of_ne hp,
          fill_pre _ (cut_ne_nil i ys l)]
        rw [← ih]
        simp [hp]

/-- The rows of a rule between the words of the surrounding, which are read as
the tuple with index R. -/
def join (R : ℕ) : ℕ → List (List (Sym A)) → List (Sym A)
  | g, [] => [Sum.inr (R, g)]
  | g, row :: rows => Sum.inr (R, g) :: (row ++ join R (g+1) rows)

theorem comp_drop (v : Tup A) (g : ℕ) (h : g < v.length) :
    v.drop g = comp v g :: v.drop (g+1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [comp, List.getElem?_eq_getElem h]

theorem spell_join (R : ℕ) (ys : ℕ → Tup A) (rows : List (List (Sym A))) :
    ∀ g, (ys R).length = g + rows.length + 1 →
      spell ys (join R g rows) = fill ((ys R).drop g) (rows.map (spell ys)) := by
  induction rows with
  | nil =>
    intro g h
    rw [comp_drop _ _ (by simp at h; omega)]
    simp [join, spell, fill]
  | cons row rows ih =>
    intro g h
    rw [comp_drop _ _ (by simp at h; omega)]
    simp only [join, spell, spell_append, List.map_cons, fill]
    rw [ih (g+1) (by simp at h ⊢; omega)]
    simp

theorem filter_join {R i : ℕ} (hi : i ≠ R) (rows : List (List (Sym A))) :
    ∀ g, (vars (join R g rows)).filter (fun p => decide (p.1 = i)) =
      (vars rows.flatten).filter (fun p => decide (p.1 = i)) := by
  induction rows with
  | nil => intro g; simp [join, vars, hi.symm]
  | cons row rows ih =>
    intro g
    simp [join, vars, hi.symm, vars_append, List.filter_append, ih (g+1)]

/-- The words around child i, when the words around the parent are vs. -/
def down (vs : Tup A) (r : Rule A N) (i : ℕ) (ys : ℕ → Tup A) : Tup A :=
  cut i (Function.update ys r.rank vs) (join r.rank 0 r.body)

theorem spell_congr {ys zs : ℕ → Tup A} {l : List (Sym A)}
    (h : ∀ p ∈ vars l, ys p.1 = zs p.1) : spell ys l = spell zs l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a => simp only [spell]; rw [ih h]
    | inr p =>
      simp only [spell]
      rw [h p (by simp [vars]), ih (fun q hq => h q (by simp [vars, hq]))]

theorem eval_congr {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {ys zs : ℕ → Tup A}
    (h : ∀ i < r.rank, ys i = zs i) : r.eval ys = r.eval zs := by
  refine List.map_congr_left fun row hrow => spell_congr fun p hp => h _ (G.bound _ _ hr p ?_)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hrow
  rw [hl]
  simp [vars_append, hp]

theorem down_length {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {i : ℕ} (hi : i < r.rank)
    (vs : Tup A) (ys : ℕ → Tup A) : (down vs r i ys).length = G.fan (r.child i) + 1 := by
  rw [down, cut_length, filter_join (by omega), G.ordered _ _ hr i hi]
  simp

theorem comp_range (y : Tup A) : (List.range y.length).map (fun j => comp y j) = y := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp [comp, List.getElem?_eq_getElem h₂]

theorem fill_down {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {i : ℕ} (hi : i < r.rank)
    {vs : Tup A} (hv : vs.length = G.fan X + 1) (ys : ℕ → Tup A) {y : Tup A}
    (hy : y.length = G.fan (r.child i)) :
    fill (down vs r i ys) y = fill vs (r.eval (Function.update ys i y)) := by
  have h := fill_cut i (Function.update ys r.rank vs) y (join r.rank 0 r.body)
  rw [filter_join (by omega), G.ordered _ _ hr i hi, List.map_map, ← hy] at h
  have e : (List.range y.length).map ((fun p : ℕ × ℕ => comp y p.2) ∘ fun j => (i, j)) = y :=
    comp_range y
  rw [e] at h
  rw [down, h, spell_join]
  · have hne : r.rank ≠ i := by omega
    have e1 : Function.update (Function.update ys r.rank vs) i y r.rank = vs := by
      rw [Function.update_of_ne hne, Function.update_self]
    rw [e1]
    have := eval_congr hr (ys := Function.update (Function.update ys r.rank vs) i y)
      (zs := Function.update ys i y) (by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, Function.update_of_ne (by omega),
            Function.update_of_ne hji])
    simp only [Rule.eval] at this
    rw [this]
    rfl
  · rw [Function.update_of_ne (by omega), Function.update_self, hv, G.rows _ _ hr]
    omega

variable (G)

/-- The words around a node with head X in a sentence tree. -/
inductive Ctx : N → Tup A → Prop
  | root : Ctx G.start [[], []]
  | step {X : N} {vs : Tup A} (hX : Ctx X vs) {r : Rule A N} (hr : (X, r) ∈ G.rules)
      {i : ℕ} (hi : i < r.rank) (ys : ℕ → Tup A)
      (kids : ∀ j < r.rank, j ≠ i → Der G (r.child j) (ys j)) :
      Ctx (r.child i) (down vs r i ys)

variable {G}

theorem Ctx.length {X : N} {vs : Tup A} (h : Ctx G X vs) : vs.length = G.fan X + 1 := by
  cases h with
  | root => simp [G.start_fan]
  | step _ hr hi ys _ => exact down_length hr hi _ _

/-- Lemma 2.4(a). The words around a node do not depend on its subtree, and
every yield of its head may be put there. -/
theorem Ctx.accepts {X : N} {vs : Tup A} (h : Ctx G X vs) :
    ∀ {y : Tup A}, Der G X y → fill vs y ∈ lang G := by
  induction h with
  | root =>
    intro y hy
    have hl := hy.length
    rw [G.start_fan] at hl
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa [fill, lang] using hy
  | @step X vs hX r hr i hi ys kids ih =>
    intro y hy
    rw [fill_down hr hi hX.length ys hy.length]
    refine ih (Der.node hr _ fun j hj => ?_)
    by_cases hji : j = i
    · subst hji; simpa using hy
    · rw [Function.update_of_ne hji]; exact kids j hj hji

/-! ### Lengths -/

theorem length_spell (ys : ℕ → Tup A) (l : List (Sym A)) :
    (spell ys l).length = letters l + ((vars l).map fun p => (comp (ys p.1) p.2).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [spell, letters, vars, ih] <;> omega

theorem total_rows (ys : ℕ → Tup A) (rows : List (List (Sym A))) :
    total (rows.map (spell ys)) =
      letters rows.flatten + ((vars rows.flatten).map fun p => (comp (ys p.1) p.2).length).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [total, List.map_cons, List.sum_cons, List.flatten_cons, letters_append,
      vars_append, List.map_append, List.sum_append, length_spell] at ih ⊢
    omega

theorem sum_by_child (g : ℕ × ℕ → ℕ) (R : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 < R) :
    (l.map g).sum = ∑ i ∈ range R, ((l.filter (fun p => decide (p.1 = i))).map g).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have e : ∀ i, (((p :: l).filter (fun p => decide (p.1 = i))).map g).sum =
        (if p.1 = i then g p else 0) + ((l.filter (fun p => decide (p.1 = i))).map g).sum := by
      intro i
      by_cases hp : p.1 = i <;> simp [hp]
    simp only [e, Finset.sum_add_distrib]
    rw [← ih fun q hq => h q (List.mem_cons_of_mem _ hq), Finset.sum_ite_eq,
      if_pos (mem_range.mpr (h p (List.mem_cons_self ..)))]
    simp

theorem total_eq_sum (y : Tup A) :
    ((List.range y.length).map fun j => (comp y j).length).sum = total y := by
  conv_rhs => rw [← comp_range y]
  simp [total, Function.comp_def]

/-- Neither copying nor deletion: the length of a yield is the number of letters
of the rule plus the lengths of the yields of the children. -/
theorem total_eval {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {ys : ℕ → Tup A}
    (hy : ∀ i < r.rank, (ys i).length = G.fan (r.child i)) :
    total (r.eval ys) = letters r.body.flatten + ∑ i ∈ range r.rank, total (ys i) := by
  rw [Rule.eval, total_rows, sum_by_child _ r.rank _ (G.bound _ _ hr)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [G.ordered _ _ hr i hi, List.map_map, ← hy i hi]
  exact total_eq_sum (ys i)

theorem total_pre (w : List A) {vs : Tup A} (h : vs ≠ []) :
    total (pre w vs) = w.length + total vs := by
  cases vs with
  | nil => exact (h rfl).elim
  | cons v vs => simp [pre, total]; omega

theorem total_cut (i : ℕ) (ys : ℕ → Tup A) (l : List (Sym A)) :
    total (cut i ys l) = letters l +
      (((vars l).filter (fun p => decide (p.1 ≠ i))).map fun p => (comp (ys p.1) p.2).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a =>
      simp only [cut, total_pre _ (cut_ne_nil i ys l), ih, letters, vars, List.length_singleton]
      omega
    | inr p =>
      by_cases hp : p.1 = i
      · have : total ([] :: cut i ys l) = total (cut i ys l) := by simp [total]
        simp only [cut, hp, if_true, this, ih, letters, vars]
        simp [hp]
      · simp only [cut, hp, if_false, total_pre _ (cut_ne_nil i ys l), ih, letters, vars]
        simp [hp]
        omega

theorem length_fill : ∀ {vs y : Tup A}, vs.length = y.length + 1 →
    (fill vs y).length = total vs + total y
  | [], _, h => by simp at h
  | v :: vs, [], h => by
    have : vs = [] := by simpa using h
    subst this
    simp [fill, total]
  | v :: vs, y :: ys, h => by
    have := length_fill (vs := vs) (y := ys) (by simpa using h)
    simp only [fill, List.length_append, this, total, List.map_cons, List.sum_cons]
    omega

/-- The words around a child: those around the parent, the letters of the rule
and the yields of the other children. -/
theorem total_down {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) {i : ℕ} (hi : i < r.rank)
    {vs : Tup A} (hv : vs.length = G.fan X + 1) {ys : ℕ → Tup A}
    (hy : ∀ j < r.rank, j ≠ i → (ys j).length = G.fan (r.child j)) :
    total (down vs r i ys) = total vs + letters r.body.flatten +
      ∑ j ∈ (range r.rank).erase i, total (ys j) := by
  -- fill the hole with empty words and compare lengths
  let e : Tup A := List.replicate (G.fan (r.child i)) []
  have he : e.length = G.fan (r.child i) := by simp [e]
  have h0 : total e = 0 := by simp [e, total]
  have hl := congrArg List.length (fill_down hr hi hv ys he)
  have hev : (r.eval (Function.update ys i e)).length = G.fan X := by
    simp [Rule.eval, G.rows _ _ hr]
  rw [length_fill (by rw [down_length hr hi, he]), length_fill (by rw [hv, hev]), h0,
    total_eval hr] at hl
  · rw [← Finset.add_sum_erase _ _ (mem_range.mpr hi)] at hl
    have hs : ∑ j ∈ (range r.rank).erase i, total (Function.update ys i e j) =
        ∑ j ∈ (range r.rank).erase i, total (ys j) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hs, Function.update_self, h0] at hl
    omega
  · intro j hj
    by_cases hji : j = i
    · subst hji; simpa using he
    · rw [Function.update_of_ne hji]; exact hy j hj hji

/-! ### Thickness, Definition 2.3 -/

variable (G)

/-- Every nonterminal and every rule occurs in a sentence tree. -/
structure Trim : Prop where
  occurs : ∀ X, ∃ vs, Ctx G X vs
  productive : ∀ X, ∃ y, Der G X y

/-- The least total yield length μ(X). -/
noncomputable def mu (X : N) : ℕ := sInf {n | ∃ y, Der G X y ∧ total y = n}

/-- The least total yield length μ(π) of a tree with the rule at its root. -/
noncomputable def ruleMu (r : Rule A N) : ℕ :=
  letters r.body.flatten + ∑ i ∈ range r.rank, mu G (r.child i)

/-- The rule thickness is at most T: T ≥ 1, and each rule is used in a sentence of
length at most T. -/
def ThickLE (T : ℕ) : Prop := 1 ≤ T ∧ ∀ X r, (X, r) ∈ G.rules → ∃ vs ys, Ctx G X vs ∧
  (∀ i < r.rank, Der G (r.child i) (ys i)) ∧ (fill vs (r.eval ys)).length ≤ T

variable {G}

theorem mu_le {X : N} {y : Tup A} (h : Der G X y) : mu G X ≤ total y := Nat.sInf_le ⟨y, h, rfl⟩

theorem mu_attained (hG : Trim G) (X : N) : ∃ y, Der G X y ∧ total y = mu G X := by
  obtain ⟨y, hy⟩ := hG.productive X
  exact Nat.sInf_mem (s := {n | ∃ y, Der G X y ∧ total y = n}) ⟨_, y, hy, rfl⟩

/-- Lemma 2.4(b): μ(A) ≤ μ(π). -/
theorem mu_le_ruleMu (hG : Trim G) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) :
    mu G X ≤ ruleMu G r := by
  choose y hy hm using mu_attained hG
  have h := mu_le (Der.node hr (fun i => y (r.child i)) fun i _ => hy _)
  rw [total_eval hr fun i _ => (hy _).length] at h
  simpa [ruleMu, hm] using h

/-- Lemma 2.4(b): a_π ≤ μ(π) ≤ τ_rule. -/
theorem ruleMu_le {T : ℕ} (hT : ThickLE G T) {X : N} {r : Rule A N} (hr : (X, r) ∈ G.rules) :
    letters r.body.flatten ≤ ruleMu G r ∧ ruleMu G r ≤ T := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  obtain ⟨vs, ys, hv, hy, hl⟩ := hT.2 X r hr
  have hD := Der.node hr ys hy
  rw [length_fill (by rw [hv.length, hD.length]), total_eval hr fun i hi => (hy i hi).length] at hl
  have : ∑ i ∈ range r.rank, mu G (r.child i) ≤ ∑ i ∈ range r.rank, total (ys i) :=
    Finset.sum_le_sum fun i hi => mu_le (hy i (mem_range.mp hi))
  unfold ruleMu
  omega

/-- Lemma 2.4(b): τ_nt ≤ τ_rule. -/
theorem mu_le_thick (hG : Trim G) {T : ℕ} (hT : ThickLE G T) (X : N) : mu G X ≤ T := by
  obtain ⟨y, hy⟩ := hG.productive X
  cases hy with
  | node hr _ _ => exact (mu_le_ruleMu hG hr).trans (ruleMu_le hT hr).2

/-- With {λ} as language every least length is zero and the rule thickness is one,
as stated after Definition 2.3. -/
theorem empty_word_measures (hG : Trim G) (hL : lang G = {[]}) :
    (∀ X, mu G X = 0) ∧ ThickLE G 1 := by
  have h0 {X : N} {vs y : Tup A} (hv : Ctx G X vs) (hy : Der G X y) :
      (fill vs y).length = 0 := by
    have := hv.accepts hy
    rw [hL] at this
    simp [Set.mem_singleton_iff.mp this]
  constructor
  · intro X
    obtain ⟨vs, hv⟩ := hG.occurs X
    obtain ⟨y, hy⟩ := hG.productive X
    have := h0 hv hy
    rw [length_fill (by rw [hv.length, hy.length])] at this
    exact Nat.le_zero.mp ((mu_le hy).trans (by omega))
  · refine ⟨le_rfl, fun X r hr => ?_⟩
    obtain ⟨vs, hv⟩ := hG.occurs X
    choose y hy using hG.productive
    exact ⟨vs, fun i => y (r.child i), hv, fun i _ => hy _,
      (h0 hv (Der.node hr _ fun i _ => hy _)).le.trans (Nat.zero_le _)⟩

end P13.General
