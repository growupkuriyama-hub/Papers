import P13.PrintedSubstitution
import P13.GeneralEdition

/-! Definition 3.1 and Lemmas 3.2 and 3.3 in the printed form. The operators are
written as grammars in the sense of Definition 2.2 whose nonterminals are the start symbol Ŝ
and the observed tuples, with the rules (S), (U) and (D). The rule (U) uses the relation ≈_{K,s}.
At the end the languages are shown to be those of the executable operators. -/
namespace P13.Printed

open P11.FixedTyping P13.General P13.MCFG.TupleLearning.NativeLearner
open P13.TupleContext hiding fill

variable {A S : Type*} [Semigroup S]

/-! ### Contexts of the children of a template -/

theorem child_context {R : ℕ} {n : ℕ → ℕ} {ρ : List (List (Sym A))} (h : Tpl R n ρ) {D : Tup A}
    (hD : IsContext ρ.length D) {ζ : ℕ → Tup A} {i : ℕ} (hi : i < R)
    (hζ : ∀ j < R, j ≠ i → Pos (ζ j) ∧ (ζ j).length = n j) :
    ∃ E, IsContext (n i) E ∧ ∀ y : Tup A, y.length = n i →
      fill E y = fill D (ρ.map (spell (Function.update ζ i y))) := by
  have hl : (cut i (Function.update ζ R D) (join R 0 ρ)).length = n i + 1 := by
    have := (fill_child h hi hD.1 (y := List.replicate (n i) []) (by simp) ζ).2
    simpa using this
  refine ⟨cut i (Function.update ζ R D) (join R 0 ρ), ⟨hl, ?_⟩, fun y hy =>
    (fill_child h hi hD.1 hy ζ).1⟩
  refine cut_inner _ _ _ (adj_join (by omega) ρ 0 ?_ ?_ (fun row hr => (h.rows row hr).2) ?_)
  · rw [Function.update_self, hD.1]; omega
  · intro j h1 h2
    rw [Function.update_self] at h2 ⊢
    exact inner_comp hD.2 h1 h2
  · intro p hp hpi
    obtain ⟨h1, h2⟩ := h.index hp
    rw [Function.update_of_ne (by omega)]
    obtain ⟨p1, p2⟩ := hζ _ h1 hpi
    exact comp_ne p1 (by rw [p2]; exact h2)

/-! ### The names and the rules -/

/-- An observed tuple: its components are nonempty and it has an observed context. -/
def Observed (K : Set (List A)) (x : Tup A) : Prop := Pos x ∧ (dist K x).Nonempty

/-- The nonterminals: Ŝ, written `none`, and ⟦x⟧ for the observed tuples x of arity 1,…,f. -/
abbrev Name (K : Set (List A)) (f : ℕ) :=
  Option {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x}

open Classical in
/-- ⟦x⟧. -/
noncomputable def name (K : Set (List A)) (f : ℕ) (x : Tup A) : Name K f :=
  if h : (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x then some ⟨x, h⟩ else none

theorem name_some {K : Set (List A)} {f : ℕ} (x : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧
    Observed K x}) : name K f x.1 = some x := by simp [name, x.2]

/-- x ≈_{K,s} z. -/
def Approx (s : PosWord A →ₙ* S) (K : Set (List A)) (x z : Tup A) : Prop :=
  ty s x = ty s z ∧ (dist K x ∩ dist K z).Nonempty

theorem Approx.refl {s : PosWord A →ₙ* S} {K : Set (List A)} {x : Tup A} (h : Observed K x) :
    Approx s K x x := ⟨rfl, by rw [Set.inter_self]; exact h.2⟩

theorem Approx.symm {s : PosWord A →ₙ* S} {K : Set (List A)} {x z : Tup A} (h : Approx s K x z) :
    Approx s K z x := ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

def fanOf {K : Set (List A)} {f : ℕ} : Name K f → ℕ
  | none => 1
  | some x => x.1.length

/-- The template (x₁,…,x_d) for one child. -/
def idRows (d : ℕ) : List (List (Sym A)) := (List.range d).map fun j => [Sum.inr (0, j)]

/-- The rules (S), (U) and (D) of Definition 3.1. The ranks allowed in (D) are given by a
predicate: `(· ≤ c)` for the rank cap c, and `fun _ => True` for all ranks. -/
inductive MRule (s : PosWord A →ₙ* S) (K : Set (List A)) (f : ℕ) (cap : ℕ → Prop) :
    Name K f → Rule A (Name K f) → Prop
  | start (w : List A) (hw : w ∈ K) (h0 : w ≠ []) :
      MRule s K f cap none ⟨1, fun _ => name K f [w], [[Sum.inr (0, 0)]]⟩
  | empty (h : [] ∈ K) : MRule s K f cap none ⟨0, fun _ => none, [[]]⟩
  | link (x z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x})
      (h : Approx s K x.1 z.1) :
      MRule s K f cap (some x) ⟨1, fun _ => some z, idRows x.1.length⟩
  | dec (z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x}) (k : ℕ)
      (ys : ℕ → Tup A) (ρ : List (List (Sym A))) (hk : cap k)
      (hρ : Tpl k (fun i => (ys i).length) ρ)
      (hy : ∀ i < k, Pos (ys i) ∧ 1 ≤ (ys i).length ∧ (ys i).length ≤ f)
      (hz : z.1 = ρ.map (spell ys)) :
      MRule s K f cap (some z) ⟨k, fun i => name K f (ys i), ρ⟩

variable {s : PosWord A →ₙ* S} {K : Set (List A)} {f : ℕ} {cap : ℕ → Prop}

/-- The tuples y_i in (D) are observed. -/
theorem child_observed {k : ℕ} {ys : ℕ → Tup A} {ρ : List (List (Sym A))}
    (hρ : Tpl k (fun i => (ys i).length) ρ) (hy : ∀ i < k, Pos (ys i))
    (hz : (dist K (ρ.map (spell ys))).Nonempty) {i : ℕ} (hi : i < k) : Observed K (ys i) := by
  obtain ⟨D, hD, h1⟩ := hz
  rw [List.length_map] at hD
  obtain ⟨E, hE, h2⟩ := child_context hρ hD hi (ζ := ys) fun j hj _ => ⟨hy j hj, rfl⟩
  refine ⟨hy i hi, E, hE, ?_⟩
  rw [h2 _ rfl, Function.update_eq_self]
  exact h1

theorem name_child {z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x}} {k : ℕ}
    {ys : ℕ → Tup A} {ρ : List (List (Sym A))} (hρ : Tpl k (fun i => (ys i).length) ρ)
    (hy : ∀ i < k, Pos (ys i) ∧ 1 ≤ (ys i).length ∧ (ys i).length ≤ f)
    (hz : z.1 = ρ.map (spell ys)) {i : ℕ} (hi : i < k) :
    ∃ h, name K f (ys i) = some ⟨ys i, h⟩ :=
  ⟨⟨(hy i hi).2, child_observed hρ (fun j hj => (hy j hj).1) (hz ▸ z.2.2.2) hi⟩, by
    simp only [name]; rw [dif_pos]⟩

theorem name_datum (hf : 1 ≤ f) {w : List A} (hw : w ∈ K) (h0 : w ≠ []) :
    ∃ h, name K f [w] = some ⟨[w], h⟩ := by
  have : (1 ≤ [w].length ∧ [w].length ≤ f) ∧ Observed K [w] := by
    refine ⟨⟨le_rfl, hf⟩, ?_, [[], []], isContext_one _ _, by simpa [fill] using hw⟩
    intro u hu; rw [List.mem_singleton.mp hu]; exact h0
  exact ⟨this, by simp only [name]; rw [dif_pos]⟩

theorem vars_idRows (d : ℕ) :
    vars (idRows (A := A) d).flatten = (List.range d).map fun j => (0, j) := by
  unfold idRows
  induction List.range d with
  | nil => rfl
  | cons j l ih => simp [vars, ih]

theorem eval_idRows {ys : ℕ → Tup A} {d : ℕ} (h : (ys 0).length = d) :
    (idRows d).map (spell ys) = ys 0 := by
  subst h
  conv_rhs => rw [← comp_range (ys 0)]
  simp [idRows, spell]

theorem fanOf_name_one {w : List A} : fanOf (name K f [w]) = 1 := by
  unfold name; split_ifs <;> rfl

/-- The grammar MRec_{f,s}(K), with a bound on the rank of the rules (D). -/
noncomputable def MRec (s : PosWord A →ₙ* S) (K : Set (List A)) (f : ℕ) (cap : ℕ → Prop) :
    Grammar A (Name K f) where
  fan := fanOf
  fan_pos := by rintro (_ | x); exacts [Nat.one_pos, x.2.1.1]
  start := none
  start_fan := rfl
  rules := {p | MRule s K f cap p.1 p.2}
  rows := by
    rintro X r (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩)
    · rfl
    · rfl
    · simp [idRows, fanOf]
    · simp [fanOf, hz]
  bound := by
    rintro X r (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩) p hp
    · simp [vars] at hp; simp [hp]
    · simp [vars] at hp
    · rw [vars_idRows] at hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact Nat.one_pos
    · exact hρ.bnd p hp
  ordered := by
    rintro X r (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩) i hi
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp only [fanOf_name_one]
      simp [vars, List.range_succ]
    · exact absurd hi (Nat.not_lt_zero i)
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simp only [vars_idRows, fanOf, typ_len h.1]
      rw [List.filter_eq_self.mpr]
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      simp
    · obtain ⟨_, h2⟩ := name_child hρ hy hz hi
      simp only [h2, fanOf]
      exact hρ.ord i hi

/-- MRec^{≤c}_{f,s}(K). -/
noncomputable abbrev MRecCap (s : PosWord A →ₙ* S) (K : Set (List A)) (f c : ℕ) :=
  MRec s K f (· ≤ c)

/-- MRec_{f,s}(K), with rules of all ranks. -/
noncomputable abbrev MRecAll (s : PosWord A →ₙ* S) (K : Set (List A)) (f : ℕ) :=
  MRec s K f fun _ => True

theorem der_start {w v : List A} (hw : w ∈ K) (h0 : w ≠ [])
    (h : Der (MRec s K f cap) (name K f [w]) [v]) : v ∈ lang (MRec s K f cap) := by
  have := Der.node (G := MRec s K f cap) (X := none) (.start w hw h0) (fun _ => [v])
    fun i _ => h
  simpa [Rule.eval, spell, comp] using this

theorem der_empty (h : [] ∈ K) : [] ∈ lang (MRec s K f cap) := by
  have := Der.node (G := MRec s K f cap) (X := none) (.empty h) (fun _ => [])
    fun i hi => absurd hi (Nat.not_lt_zero i)
  simpa [Rule.eval, spell] using this

theorem der_link {x z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x}}
    (h : Approx s K x.1 z.1) {o : Tup A} (hd : Der (MRec s K f cap) (some z) o) :
    Der (MRec s K f cap) (some x) o := by
  have := Der.node (G := MRec s K f cap) (.link x z h) (fun _ => o) fun i _ => hd
  have hl : o.length = x.1.length := by rw [hd.length]; exact (typ_len h.1).symm
  simpa only [Rule.eval, eval_idRows (ys := fun _ => o) hl] using this

theorem der_dec {z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ f) ∧ Observed K x}} {k : ℕ}
    {ys vs : ℕ → Tup A} {ρ : List (List (Sym A))} (hk : cap k)
    (hρ : Tpl k (fun i => (ys i).length) ρ)
    (hy : ∀ i < k, Pos (ys i) ∧ 1 ≤ (ys i).length ∧ (ys i).length ≤ f)
    (hz : z.1 = ρ.map (spell ys)) (kids : ∀ i < k, Der (MRec s K f cap) (name K f (ys i)) (vs i)) :
    Der (MRec s K f cap) (some z) (ρ.map (spell vs)) :=
  Der.node (G := MRec s K f cap) (.dec z k ys ρ hk hρ hy hz) vs kids

/-! ### Lemma 3.3 -/

/-- Lemma 3.3(a). -/
theorem good_template_equiv {L : Set (List A)} {k : ℕ} {ρ : List (List (Sym A))}
    {ys zs : ℕ → Tup A} (hρ : Tpl k (fun i => (ys i).length) ρ) (hy : ∀ i < k, Pos (ys i))
    (hz : ∀ i < k, Pos (zs i)) (h : ∀ i < k, Equiv s L (ys i) (zs i)) :
    Equiv s L (ρ.map (spell ys)) (ρ.map (spell zs)) :=
  equiv_iff.mpr (template_equiv hρ (fun _ _ => rfl) hy hz fun i hi => equiv_iff.mp (h i hi))

/-- Every yield of ⟦x⟧ is equivalent to x, and every yield of Ŝ is a word of the target. -/
theorem names_sound {L : Set (List A)} {h : ℕ} (hfh : f ≤ h) (hL : L ∈ Promise s h) (hf : 1 ≤ f)
    (hK : K ⊆ L) {X : Name K f} {y : Tup A} (hd : Der (MRec s K f cap) X y) :
    (X = none → ∃ w ∈ L, y = [w]) ∧ ∀ x, X = some x → Pos y ∧ Equiv s L x.1 y := by
  induction hd with
  | @node X r hr ys kids ih =>
    rcases hr with ⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, xs, ρ, hk, hρ, hy, hz⟩
    · refine ⟨fun _ => ?_, fun x hx => by simp at hx⟩
      obtain ⟨h1, h2⟩ := name_datum hf hw h0
      have h3 := ((ih 0 Nat.one_pos).2 _ h2).2
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (typ_len h3.1).symm
      rw [hv] at h3
      refine ⟨v, ?_, by simp [Rule.eval, spell, hv, comp]⟩
      have := ((word_equiv.mp h3).2 [] []).mp (by simpa using hK hw)
      simpa using this
    · exact ⟨fun _ => ⟨[], hK h, rfl⟩, fun x hx => by simp at hx⟩
    · refine ⟨fun hx => by simp at hx, fun x' hx => ?_⟩
      obtain rfl := Option.some.inj hx
      obtain ⟨h1, h2⟩ := (ih 0 Nat.one_pos).2 z rfl
      have hl : (ys 0).length = x.1.length := by rw [← typ_len h2.1, typ_len h.1]
      simp only [Rule.eval, eval_idRows hl]
      refine ⟨h1, Equiv.trans ?_ h2⟩
      obtain ⟨E, h3, h4⟩ := h.2
      exact equiv_of_shared hL x.2.1.1 (x.2.1.2.trans hfh) x.2.2.1 z.2.2.1 h.1 h3.1 (hK h3.2) (hK h4.2)
    · refine ⟨fun hx => by simp at hx, fun x' hx => ?_⟩
      obtain rfl := Option.some.inj hx
      have hc : ∀ i < k, Pos (ys i) ∧ Equiv s L (xs i) (ys i) := fun i hi => by
        obtain ⟨_, h2⟩ := name_child hρ hy hz hi
        exact (ih i hi).2 _ h2
      have h1 := good_template_equiv hρ (fun i hi => (hy i hi).1) (fun i hi => (hc i hi).1)
        fun i hi => (hc i hi).2
      rw [hz]
      exact ⟨pos_rows hρ (fun i hi => (typ_len (hc i hi).2.1).symm) fun i hi => (hc i hi).1, h1⟩

theorem chain_of_splits {α : Type*} {R : α → α → Prop} : ∀ l : List α,
    (∀ l₁ l₂ a b, l = l₁ ++ a :: b :: l₂ → R a b) → l.Chain' R
  | [], _ => List.chain'_nil
  | [a], _ => List.chain'_singleton a
  | a :: b :: l, h => List.chain'_cons.mpr ⟨h [] l a b rfl,
      chain_of_splits (b :: l) fun l₁ l₂ c d e => h (a :: l₁) l₂ c d (by rw [e]; rfl)⟩

theorem spell_literal (ys : ℕ → Tup A) (w : List A) : spell ys (w.map Sum.inl) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [spell, ih]

theorem vars_literal (w : List A) : vars (w.map Sum.inl : List (Sym A)) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [vars] using ih

theorem data_generated (hf : 1 ≤ f) (h0 : cap 0) : K ⊆ lang (MRec s K f cap) := by
  intro w hw
  by_cases hw0 : w = []
  · rw [hw0] at hw ⊢; exact der_empty hw
  obtain ⟨h1, h2⟩ := name_datum hf hw hw0
  refine der_start hw hw0 ?_
  rw [h2]
  have hT : Tpl 0 (fun i => ((fun _ => []) i : Tup A).length) [w.map Sum.inl] := by
    refine ⟨by simp [vars_literal], fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    intro row hrow
    rw [List.mem_singleton.mp hrow]
    refine ⟨by simpa using hw0, ?_⟩
    rw [General.Sep, List.chain'_map]
    exact chain_of_splits _ fun _ _ _ _ _ _ _ _ h => by simp at h
  have := der_dec (s := s) (cap := cap) (z := ⟨[w], h1⟩) (vs := fun _ => []) h0 hT
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (by simp [spell_literal])
    fun i hi => absurd hi (Nat.not_lt_zero i)
  simpa [spell_literal] using this

/-- Lemma 3.3(b) for the tuple operators. -/
theorem mrec_sound {L : Set (List A)} {h : ℕ} (hf : 1 ≤ f) (hfh : f ≤ h) (hL : L ∈ Promise s h)
    (h0 : cap 0) (hK : K ⊆ L) : K ⊆ lang (MRec s K f cap) ∧ lang (MRec s K f cap) ⊆ L := by
  refine ⟨data_generated hf h0, fun w hw => ?_⟩
  obtain ⟨v, hv, he⟩ := (names_sound hfh hL hf hK (X := none) hw).1 rfl
  rw [(List.cons.inj he).1]; exact hv

/-! ### Lemma 3.2 -/

theorem Der.mono {N : Type*} {G H : Grammar A N} (h : G.rules ⊆ H.rules) {X : N} {y : Tup A}
    (hd : Der G X y) : Der H X y := by
  induction hd with
  | node hr ys _ ih => exact .node (h hr) ys ih

/-- The rules of Rec_s(K): (S), (U), a letter, and a split into two nonempty words. -/
inductive WRule (s : PosWord A →ₙ* S) (K : Set (List A)) : Name K 1 → Rule A (Name K 1) → Prop
  | start (w : List A) (hw : w ∈ K) (h0 : w ≠ []) :
      WRule s K none ⟨1, fun _ => name K 1 [w], [[Sum.inr (0, 0)]]⟩
  | empty (h : [] ∈ K) : WRule s K none ⟨0, fun _ => none, [[]]⟩
  | link (x z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ 1) ∧ Observed K x})
      (h : Approx s K x.1 z.1) : WRule s K (some x) ⟨1, fun _ => some z, idRows x.1.length⟩
  | letter (z : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ 1) ∧ Observed K x}) (a : A)
      (hz : z.1 = [[a]]) : WRule s K (some z) ⟨0, fun _ => name K 1 [], [[Sum.inl a]]⟩
  | split (x : {x : Tup A // (1 ≤ x.length ∧ x.length ≤ 1) ∧ Observed K x}) (y z : List A)
      (hy : y ≠ []) (hz : z ≠ []) (hx : x.1 = [y ++ z]) :
      WRule s K (some x) ⟨2, fun i => name K 1 [if i = 0 then y else z],
        [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩

theorem split_tpl (y z : List A) :
    Tpl 2 (fun i => [if i = 0 then y else z].length) [([Sum.inr (0, 0), Sum.inr (1, 0)] : List (Sym A))] := by
  refine ⟨by simp [vars], fun i hi => ?_, fun row hrow => ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [vars, List.range_succ]
  · rw [List.mem_singleton.mp hrow]
    refine ⟨by simp, ?_⟩
    simp only [General.Sep, List.chain'_cons, List.chain'_singleton, and_true]
    intro i j k h1 h2
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
    omega

/-- The rules of Rec_s(K) are rules of the tuple operator at fan-out one. -/
theorem wrule_mrule (h0 : cap 0) (h2 : cap 2) {X : Name K 1} {r : Rule A (Name K 1)}
    (h : WRule s K X r) : MRule s K 1 cap X r := by
  rcases h with ⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, a, hz⟩ | ⟨x, y, z, hy, hz, hx⟩
  · exact .start w hw h0
  · exact .empty h
  · exact .link x z h
  · refine .dec z 0 (fun _ => []) _ h0 ⟨by simp [vars], fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (by simp [hz, spell])
    intro row hrow
    rw [List.mem_singleton.mp hrow]
    exact ⟨by simp, List.chain'_singleton _⟩
  · refine .dec x 2 (fun i => [if i = 0 then y else z]) _ h2 (split_tpl y z) (fun i _ => ?_)
      (by simp [hx, spell, comp])
    refine ⟨fun u hu => ?_, le_rfl, le_rfl⟩
    rw [List.mem_singleton.mp hu]
    split_ifs
    · exact hy
    · exact hz

/-- The grammar Rec_s(K) of TCS #1. -/
noncomputable def Rec (s : PosWord A →ₙ* S) (K : Set (List A)) : Grammar A (Name K 1) :=
  { MRecAll s K 1 with
    rules := {p | WRule s K p.1 p.2}
    rows := fun X r h => (MRecAll s K 1).rows X r (wrule_mrule trivial trivial h)
    bound := fun X r h => (MRecAll s K 1).bound X r (wrule_mrule trivial trivial h)
    ordered := fun X r h => (MRecAll s K 1).ordered X r (wrule_mrule trivial trivial h) }

theorem observed_word {w : List A} (h0 : w ≠ []) {u v : List A} (h : u ++ w ++ v ∈ K) :
    ∃ h, name K 1 [w] = some ⟨[w], h⟩ := by
  have : (1 ≤ [w].length ∧ [w].length ≤ 1) ∧ Observed K [w] := by
    refine ⟨⟨le_rfl, le_rfl⟩, ?_, [u, v], isContext_one _ _, h⟩
    intro x hx; rw [List.mem_singleton.mp hx]; exact h0
  exact ⟨this, by simp only [name]; rw [dif_pos]⟩

/-- Read the letters and variables of a template from left to right by binary splits. -/
theorem read_row {ys vs : ℕ → Tup A} : ∀ row : List (Sym A), row ≠ [] →
    (∀ p ∈ vars row, p.2 = 0 ∧ (ys p.1).length = 1 ∧ (vs p.1).length = 1 ∧ Pos (ys p.1) ∧
      Der (Rec s K) (name K 1 (ys p.1)) (vs p.1)) →
    ∀ u v : List A, u ++ spell ys row ++ v ∈ K →
      Der (Rec s K) (name K 1 [spell ys row]) [spell vs row]
  | [], h, _, _, _, _ => (h rfl).elim
  | x :: rest, _, hv, u, v, hK => by
    have hx0 : spell ys [x] ≠ [] := by
      rcases x with a | ⟨i, j⟩
      · simp [spell]
      · obtain ⟨h1, h2, _, h4, _⟩ := hv (i, j) (by simp [vars])
        simp only at h1 h2 h4
        subst h1
        simpa [spell] using comp_ne h4 (j := 0) (by omega)
    -- the first symbol
    have first : ∀ u' v' : List A, u' ++ spell ys [x] ++ v' ∈ K →
        Der (Rec s K) (name K 1 [spell ys [x]]) [spell vs [x]] := by
      intro u' v' h'
      rcases x with a | ⟨i, j⟩
      · obtain ⟨h1, h2⟩ := observed_word (by simp [spell]) h'
        rw [h2]
        have := Der.node (G := Rec s K) (.letter ⟨_, h1⟩ a (by simp [spell])) (fun _ => [])
          fun i hi => absurd hi (Nat.not_lt_zero i)
        simpa [Rule.eval, spell] using this
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hv (i, j) (by simp [vars])
        simp only at h1 h2 h3 h4 h5
        subst h1
        obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h2
        obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h3
        rw [hy, hz] at h5
        simpa [spell, comp, hy, hz] using h5
    by_cases hr : rest = []
    · subst hr; exact first u v hK
    have e : ∀ ζ : ℕ → Tup A, spell ζ (x :: rest) = spell ζ [x] ++ spell ζ rest := fun ζ =>
      spell_append ζ [x] rest
    have hr0 : spell ys rest ≠ [] := by
      refine spell_ne hr fun p hp => ?_
      obtain ⟨h1, h2, _, h4, _⟩ := hv p (by rcases x with a | q <;> simp [vars, hp])
      exact comp_ne h4 (by omega)
    rw [e] at hK
    have d1 := first u (spell ys rest ++ v) (by simpa using hK)
    have d2 := read_row rest hr (fun p hp => hv p (by rcases x with a | q <;> simp [vars, hp]))
      (u ++ spell ys [x]) v (by simpa using hK)
    obtain ⟨h1, h2⟩ := observed_word (K := K) (w := spell ys [x] ++ spell ys rest) (by simp [hx0]) hK
    rw [e, e, h2]
    have := Der.node (G := Rec s K) (.split ⟨_, h1⟩ _ _ hx0 hr0 rfl)
      (fun i => [if i = 0 then spell vs [x] else spell vs rest]) (by
        intro i _
        by_cases hi : i = 0
        · simpa [hi] using d1
        · simpa [hi] using d2)
    simpa [Rule.eval, spell, comp] using this

theorem mrec_rec {X : Name K 1} {y : Tup A} (hd : Der (MRec s K 1 cap) X y) :
    Der (Rec s K) X y := by
  induction hd with
  | @node X r hr vs kids ih =>
    rcases hr with ⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩
    · exact .node (G := Rec s K) (.start w hw h0) vs ih
    · exact .node (G := Rec s K) (.empty h) vs ih
    · exact .node (G := Rec s K) (.link x z h) vs ih
    · obtain ⟨⟨z, hzp⟩, rfl⟩ : ∃ z', z' = z := ⟨z, rfl⟩
      simp only at hz
      have hl : ρ.length = 1 := by
        have := hzp.1
        rw [hz, List.length_map] at this; omega
      obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp hl
      obtain ⟨D, hD, hDK⟩ := hzp.2.2
      obtain ⟨u, v, rfl⟩ := context_one (by rw [hD.1, hz]; rfl)
      rw [hz] at hDK
      have hp : ∀ p ∈ vars row, p.2 = 0 ∧ (ys p.1).length = 1 ∧ (vs p.1).length = 1 ∧
          Pos (ys p.1) ∧ Der (Rec s K) (name K 1 (ys p.1)) (vs p.1) := by
        intro p hp
        obtain ⟨h1, h2⟩ := hρ.index (p := p) (by simpa [vars_append] using hp)
        obtain ⟨p1, p2, p3⟩ := hy _ h1
        obtain ⟨_, h4⟩ := name_child (z := ⟨z, hzp⟩) hρ hy hz h1
        have h5 := (kids _ h1).length
        change _ = fanOf (name K 1 (ys p.1)) at h5
        rw [h4] at h5
        change _ = (ys p.1).length at h5
        exact ⟨by omega, by omega, by omega, p1, ih _ h1⟩
      have := read_row row (hρ.rows row (by simp)).1 hp u v hDK
      have hn : name K 1 [spell ys row] = some ⟨z, hzp⟩ := by
        have : name K 1 z = some ⟨z, hzp⟩ := name_some ⟨z, hzp⟩
        rw [← this, hz]; rfl
      rw [hn] at this
      exact this

/-- Lemma 3.2, for every set K and without any assumption on it. -/
theorem lemma_3_2 (s : PosWord A →ₙ* S) (K : Set (List A)) {c : ℕ} (hc : 2 ≤ c) :
    lang (Rec s K) = lang (MRecCap s K 1 c) ∧ lang (MRecCap s K 1 c) = lang (MRecAll s K 1) := by
  have h1 : lang (Rec s K) ⊆ lang (MRecCap s K 1 c) := fun w hw =>
    Der.mono (G := Rec s K) (H := MRecCap s K 1 c)
      (fun _ hp => wrule_mrule (cap := (· ≤ c)) (Nat.zero_le c) hc hp) hw
  have h2 : lang (MRecCap s K 1 c) ⊆ lang (MRecAll s K 1) := fun w hw => by
    refine Der.mono (G := MRecCap s K 1 c) (H := MRecAll s K 1) ?_ hw
    rintro ⟨X, r⟩ (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩)
    exacts [.start w hw h0, .empty h, .link x z h, .dec z k ys ρ trivial hρ hy hz]
  have h3 : lang (MRecAll s K 1) ⊆ lang (Rec s K) := fun w hw => mrec_rec hw
  exact ⟨h1.antisymm (h2.trans h3), h2.antisymm (h3.trans h1)⟩

/-- Lemma 3.3(b) for the word operator. -/
theorem rec_sound {L : Set (List A)} {h : ℕ} (hh : 1 ≤ h) (hL : L ∈ Promise s h) (hK : K ⊆ L) :
    K ⊆ lang (Rec s K) ∧ lang (Rec s K) ⊆ L := by
  obtain ⟨h1, h2⟩ := lemma_3_2 s K le_rfl
  rw [h1, h2]
  exact mrec_sound le_rfl hh hL trivial hK

/-! ### The executable operators -/

theorem der_md {c : ℕ} {X : Name K f} {y : Tup A} (hd : Der (MRecCap s K f c) X y) :
    ∀ x, X = some x → MD (ofHom s) K f c x.1 y := by
  induction hd with
  | @node X r hr vs kids ih =>
    rcases hr with ⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩
    · intro x hx; simp at hx
    · intro x hx; simp at hx
    · intro x' hx
      obtain rfl := Option.some.inj hx
      have h1 := ih 0 Nat.one_pos z rfl
      have hl : (vs 0).length = x.1.length := by rw [h1.props.2.2.1, typ_len h.1]
      simp only [Rule.eval, eval_idRows hl]
      obtain ⟨E, h3, h4⟩ := h.2
      exact .link h.1 x.2.2.1 z.2.2.1 h3.1.1 h3.1.2 h3.2 h4.2 h1
    · intro x' hx
      obtain rfl := Option.some.inj hx
      have hc : ∀ i < k, MD (ofHom s) K f c (ys i) (vs i) := fun i hi => by
        obtain ⟨_, h2⟩ := name_child hρ hy hz hi
        exact ih i hi _ h2
      obtain ⟨D, hD, h1⟩ := z.2.2.2
      have hz1 := z.2.1
      rw [hz] at hD h1 hz1 ⊢
      rw [List.length_map] at hD hz1
      exact .dec hk hρ (by rintro rfl; simp at hz1) hz1.2 (fun i hi => (hc i hi).props.2.2.1)
        (fun i hi => (hy i hi).1) (fun i hi => (hc i hi).props.2.1) (fun i hi => (hy i hi).2.2)
        hD.1 hD.2 h1 fun i hi _ => hc i hi

/-- The rows of an operation, with variables written as pairs. -/
def rowsOf {k : ℕ} {src : Fin k → Fin f} {dst : Fin f} (p : MCFG.TupleLearning.Operation A k src dst) :
    List (List (Sym A)) := List.ofFn fun i => (p.val.body i).map (back Fin.val)

theorem rowsOf_tpl {k : ℕ} {src : Fin k → Fin f} {dst : Fin f}
    (p : MCFG.TupleLearning.Operation A k src dst) {n : ℕ → ℕ}
    (hn : ∀ i : Fin k, n i = (src i).val + 1) : Tpl k n (rowsOf p) := by
  have hflat : (rowsOf p).flatten = (List.ofFn p.val.body).flatten.map (back Fin.val) := by
    rw [rowsOf, List.map_flatten, List.map_ofFn]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [hflat, vars_back] at hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    exact v.1.isLt
  · intro i hi
    have h := p.property.1 ⟨i, hi⟩
    rw [hflat, vars_back, List.filter_map]
    have e : ((fun q : ℕ × ℕ => decide (q.1 = i)) ∘ backVar Fin.val) =
        fun v : MCFG.Var (fun j => (src j).val + 1) => decide (v.1 = (⟨i, hi⟩ : Fin k)) := by
      funext v; simp [backVar, Fin.ext_iff]
    rw [e, h, List.map_ofFn, hn ⟨i, hi⟩]
    apply List.ext_getElem (by simp)
    intro m _ _
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by simpa using p.val.positive i, ?_⟩
    rw [General.Sep, List.chain'_map]
    refine chain_of_splits _ fun l₁ l₂ a b hab => ?_
    rcases a with a | v
    · intro i j k h; simp [back] at h
    rcases b with b | w
    · intro i j k _ h; simp [back] at h
    have := p.property.2 i l₁ l₂ v w (by simpa using hab)
    intro i j k h1 h2
    simp only [back, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
    exact this (Fin.ext (h1.1.trans h2.1.symm))

theorem rowsOf_eval {k : ℕ} {src : Fin k → Fin f} {dst : Fin f}
    (p : MCFG.TupleLearning.Operation A k src dst)
    (xs : ∀ j, MCFG.TupleLearning.Objects A f (src j)) {ys : ℕ → Tup A}
    (h : ∀ j : Fin k, ys j = asList (xs j)) : (rowsOf p).map (spell ys) = asList (p.val.eval xs) := by
  simp only [rowsOf, List.map_ofFn, asList]
  congr 1
  funext i
  exact (spell_conv h _).symm

theorem asList_name {K : Finset (Word A)} {dst : Fin f} {x : MCFG.TupleLearning.Objects A f dst}
    {E : TupleContext A (dst.val+1)} (h : E.fill x ∈ K) :
    (1 ≤ (asList x).length ∧ (asList x).length ≤ f) ∧ Observed (dataSet K) (asList x) := by
  have := dst.isLt
  refine ⟨by simp [asList]; omega, ofFn_pos x, _, by
    simpa [asList] using around_context E, ?_⟩
  have h' : (E.fill x).toList ∈ dataSet K := h
  rwa [fill_around (Nat.succ_pos _)] at h'

theorem printed_der {K : Finset (Word A)} {c : ℕ} {dst : Fin f}
    {x y : MCFG.TupleLearning.Objects A f dst} (h : PrintedDerives s K c x y) :
    ∃ hx, Der (MRecCap s (dataSet K) f c) (some ⟨asList x, hx⟩) (asList y) := by
  induction h with
  | @link dst x z o E _ ht h1 h2 _ ih =>
    obtain ⟨_, hz⟩ := ih
    refine ⟨asList_name h1, der_link (z := ⟨asList z, asList_name h2⟩) ⟨?_, ?_⟩ hz⟩
    · change ty s (asList x) = ty s (asList z)
      unfold asList; rw [ofFn_type, ofFn_type, ht]
    · have e1 : (E.fill x).toList ∈ dataSet K := h1
      have e2 : (E.fill z).toList ∈ dataSet K := h2
      rw [fill_around (Nat.succ_pos _)] at e1 e2
      exact ⟨_, ⟨by simpa [asList] using around_context E, e1⟩,
        ⟨by simpa [asList] using around_context E, e2⟩⟩
  | @decomposition k src dst p ys vs E hk h1 _ ih =>
    let ext : (∀ j, MCFG.TupleLearning.Objects A f (src j)) → ℕ → Tup A := fun xs i =>
      if h : i < k then asList (xs ⟨i, h⟩) else []
    have hext : ∀ xs, ∀ j : Fin k, ext xs j = asList (xs j) := fun xs j => by simp [ext]
    have hy := asList_name h1
    refine ⟨hy, ?_⟩
    rw [← rowsOf_eval p vs (hext vs)]
    refine der_dec (ys := ext ys) hk (rowsOf_tpl p fun i => by rw [hext]; simp [asList]) ?_
      (rowsOf_eval p ys (hext ys)).symm ?_
    · intro i hi
      have := (src ⟨i, hi⟩).isLt
      rw [hext ys ⟨i, hi⟩]
      exact ⟨ofFn_pos _, by simp [asList], by simp [asList]; omega⟩
    · intro i hi
      obtain ⟨h3, h4⟩ := ih ⟨i, hi⟩
      rw [hext ys ⟨i, hi⟩, hext vs ⟨i, hi⟩, name, dif_pos h3]
      exact h4

theorem lang_start {w : List A} (hw : w ∈ lang (MRec s K f cap)) :
    ([] ∈ K ∧ w = []) ∨ ∃ v ∈ K, v ≠ [] ∧ Der (MRec s K f cap) (name K f [v]) [w] := by
  have hw : Der (MRec s K f cap) none [w] := hw
  generalize hy : [w] = y at hw
  generalize hX : (none : Name K f) = X at hw
  cases hw with
  | node hr ys kids =>
    rcases hr with ⟨v, hv, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, xs, ρ, hk, hρ, hy, hz⟩
    · right
      refine ⟨v, hv, h0, ?_⟩
      have h1 := kids 0 Nat.one_pos
      have hl := h1.length
      change _ = fanOf (name K f [v]) at hl
      rw [fanOf_name_one] at hl
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hl
      have : w = z := by simpa [Rule.eval, spell, hz, comp] using hy
      rw [← hy, this, ← hz]; exact h1
    · exact Or.inl ⟨h, by simpa [Rule.eval, spell] using hy⟩
    · simp at hX
    · simp at hX

/-- The printed grammar MRec^{≤c}_{f,s}(K) has the language of the derivations used before. -/
theorem capped_iff (hf : 0 < f) (c : ℕ) (K : Finset (Word A)) (w : Word A) :
    w ∈ words (lang (MRecCap s (dataSet K) f c)) ↔
      PrintedPositive hf s K c w ∨ (w = 1 ∧ (1 : Word A) ∈ K) := by
  classical
  constructor
  · intro hw
    have hw : w.toList ∈ lang (MRecCap s (dataSet K) f c) := hw
    rcases lang_start hw with ⟨h1, h2⟩ | ⟨v, hv, h0, hd⟩
    · right
      exact ⟨FreeMonoid.toList.injective h2, h1⟩
    · left
      obtain ⟨h1, h2⟩ := name_datum hf hv h0
      rw [h2] at hd
      have hm := der_md hd _ rfl
      obtain ⟨px, pw, _, _, _⟩ := hm.props
      have hw0 : w.toList ≠ [] := pw _ (by simp)
      have hd := hm.printed s (MCFG.TupleLearning.root hf) px pw rfl rfl
      refine ⟨⟨FreeMonoid.ofList v, ofList_ne h0⟩, ⟨w, ofList_ne hw0⟩, hv, rfl, ?_⟩
      have e : ∀ (u : List A) (hu : u ≠ []) (h1 : Pos [u]) (h2 : [u].length =
          (MCFG.TupleLearning.root hf).val+1), toTuple _ [u] h1 h2 =
            fun _ => ⟨FreeMonoid.ofList u, ofList_ne hu⟩ := by
        intro u hu h1 h2
        funext i
        have hi : i.val = 0 := by have := i.isLt; change i.val < 0+1 at this; omega
        exact Subtype.ext (by simp [toTuple, hi])
      rw [e v h0, e w.toList hw0] at hd
      exact hd
  · rintro (⟨x, y, hx, rfl, h⟩ | ⟨rfl, h⟩)
    · obtain ⟨h1, h2⟩ := printed_der h
      have hx0 : x.val.toList ≠ [] := fun e => x.property (FreeMonoid.toList.injective e)
      refine der_start (w := x.val.toList) hx hx0 ?_
      have e : name (dataSet K) f [x.val.toList] = some ⟨_, h1⟩ := name_some ⟨_, h1⟩
      rw [e]; exact h2
    · exact der_empty h

/-- The printed grammar MRec^{≤c}_{f,s}(K) has the language of the executable operator. -/
theorem capped_language [Fintype A] [DecidableEq A] [DecidableEq S] (s : PosWord A →ₙ* S)
    (hf : 0 < f) {c : ℕ} (hc : 1 ≤ c) (K : Finset (Word A)) :
    words (lang (MRecCap s (dataSet K) f c)) = codeLanguage (ordinaryCode hf s c K) := by
  ext w
  rw [← ordinaryCode_correct, ordinary_printed_accepts_iff hf s K hc]
  exact capped_iff hf c K w

/-- Without a cap. -/
theorem uncapped_language (s : PosWord A →ₙ* S) (K : Set (List A)) :
    lang (MRecAll s K f) = ⋃ c, lang (MRecCap s K f c) := by
  have mono : ∀ {c c' : ℕ}, c ≤ c' → ∀ {X y}, Der (MRecCap s K f c) X y →
      Der (MRecCap s K f c') X y := by
    intro c c' h X y
    refine Der.mono ?_
    rintro ⟨X, r⟩ (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩)
    exacts [.start w hw h0, .empty h, .link x z h, .dec z k ys ρ (le_trans hk h) hρ hy hz]
  have key : ∀ {X y}, Der (MRecAll s K f) X y → ∃ c, Der (MRecCap s K f c) X y := by
    intro X y hd
    induction hd with
    | @node X r hr vs kids ih =>
      choose c hc using ih
      let m := r.rank + (Finset.range r.rank).sup fun i => if h : i < r.rank then c i h else 0
      have hm : ∀ i (h : i < r.rank), c i h ≤ m := by
        intro i h
        have := Finset.le_sup (f := fun i => if h : i < r.rank then c i h else 0)
          (Finset.mem_range.mpr h)
        simp only [h, dif_pos] at this
        exact this.trans (Nat.le_add_left _ _)
      refine ⟨m, .node (G := MRecCap s K f m) ?_ vs fun i h => mono (hm i h) (hc i h)⟩
      have hrk : r.rank ≤ m := Nat.le_add_right _ _
      generalize m = m at hrk
      rcases hr with ⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩
      exacts [.start w hw h0, .empty h, .link x z h, .dec z k ys ρ hrk hρ hy hz]
  ext w
  rw [Set.mem_iUnion]
  constructor
  · exact fun hw => key hw
  · rintro ⟨c, hw⟩
    refine Der.mono (G := MRecCap s K f c) (H := MRecAll s K f) ?_ hw
    rintro ⟨X, r⟩ (⟨w, hw, h0⟩ | h | ⟨x, z, h⟩ | ⟨z, k, ys, ρ, hk, hρ, hy, hz⟩)
    exacts [.start w hw h0, .empty h, .link x z h, .dec z k ys ρ trivial hρ hy hz]

/-- The printed grammar Rec_s(K) has the language of the executable word operator. -/
theorem rec_language [Fintype A] [DecidableEq A] [DecidableEq S] (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) : words (lang (Rec s (dataSet K))) =
      codeLanguage (ordinaryCode (f := 1) Nat.one_pos s 2 K) := by
  rw [(lemma_3_2 s _ le_rfl).1]
  exact capped_language s Nat.one_pos (by omega) K

end P13.Printed
