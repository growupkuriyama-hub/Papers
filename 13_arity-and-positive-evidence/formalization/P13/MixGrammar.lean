import P13.MixSplit
import P13.PrintedClasses
import P13.SecondHolePrice
import Mathlib.Data.Set.Finite.Range

/-! The language MIX has an MCFG of fan-out two and rank two (Salvati). So it is a target for
f = 2, every number of holes and every typing, although it is not context-free. -/
namespace P13.Mix

open Finset P11.FixedTyping P13.General P13.Printed P13.Observation

abbrev v (i j : ℕ) : Sym (Fin 3) := Sum.inr (i, j)
abbrev l (p : Fin 3) : Sym (Fin 3) := Sum.inl p

/-- The nonterminal `some ()` derives the pairs whose concatenation is in MIX. -/
inductive R : Option Unit → Rule (Fin 3) (Option Unit) → Prop
  | start : R none ⟨1, fun _ => some (), [[v 0 0, v 0 1]]⟩
  | nil : R (some ()) ⟨0, fun _ => some (), [[], []]⟩
  | toLeft : R (some ()) ⟨1, fun _ => some (), [[v 0 0, v 0 1], []]⟩
  | toRight : R (some ()) ⟨1, fun _ => some (), [[], [v 0 0, v 0 1]]⟩
  | cross : R (some ()) ⟨2, fun _ => some (), [[v 0 0, v 1 0], [v 1 1, v 0 1]]⟩
  | left : R (some ()) ⟨2, fun _ => some (), [[v 0 0, v 1 0, v 0 1], [v 1 1]]⟩
  | right : R (some ()) ⟨2, fun _ => some (), [[v 0 0], [v 1 0, v 0 1, v 1 1]]⟩
  | ends₁ (p q r : Fin 3) (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) :
      R (some ()) ⟨1, fun _ => some (), [[l p, v 0 0, l q], [l r, v 0 1]]⟩
  | ends₂ (p q r : Fin 3) (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) :
      R (some ()) ⟨1, fun _ => some (), [[l p, v 0 0, l q], [v 0 1, l r]]⟩
  | ends₃ (p q r : Fin 3) (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) :
      R (some ()) ⟨1, fun _ => some (), [[l p, v 0 0], [l q, v 0 1, l r]]⟩
  | ends₄ (p q r : Fin 3) (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) :
      R (some ()) ⟨1, fun _ => some (), [[v 0 0, l p], [l q, v 0 1, l r]]⟩

theorem one_child {P : ℕ → Prop} (h : P 0) : ∀ i < 1, P i := fun i hi => by
  rwa [Nat.lt_one_iff.mp hi]

def G : Grammar (Fin 3) (Option Unit) where
  fan X := if X = none then 1 else 2
  fan_pos X := by split_ifs <;> decide
  start := none
  start_fan := rfl
  rules := {p | R p.1 p.2}
  rows := by rintro X r (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  bound := by
    rintro X r (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) p hp <;> simp [vars] at hp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl | rfl | rfl <;> simp
    · rcases hp with rfl | rfl | rfl | rfl <;> simp
    · rcases hp with rfl | rfl | rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
    · rcases hp with rfl | rfl <;> simp
  ordered := by
    rintro X r (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
    · exact one_child (by simp [vars, List.range_succ])
    · exact fun i hi => absurd hi (Nat.not_lt_zero i)
    · exact one_child (by simp [vars, List.range_succ])
    · exact one_child (by simp [vars, List.range_succ])
    · exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · exact two_children (by simp [vars, List.range_succ]) (by simp [vars, List.range_succ])
    · exact one_child (by simp [vars, List.range_succ])
    · exact one_child (by simp [vars, List.range_succ])
    · exact one_child (by simp [vars, List.range_succ])
    · exact one_child (by simp [vars, List.range_succ])

/-! ### Every derived pair is balanced -/

theorem letters_sum {p q r : Fin 3} (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) : vec p + vec q + vec r = 0 := by
  revert p q r; decide

theorem sound {X : Option Unit} {y : Tup (Fin 3)} (h : Der G X y) :
    X = some () → ∃ a b, y = [a, b] ∧ disp a + disp b = 0 := by
  induction h with
  | @node X r hr ys _ ih =>
    intro hX
    rcases hr with _ | _ | _ | _ | _ | _ | _ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩
    · simp at hX
    · exact ⟨[], [], rfl, by simp⟩
    · obtain ⟨a, b, e, h⟩ := ih 0 Nat.one_pos rfl
      exact ⟨a ++ b, [], by simp [Rule.eval, spell, e, comp], by simpa using h⟩
    · obtain ⟨a, b, e, h⟩ := ih 0 Nat.one_pos rfl
      exact ⟨[], a ++ b, by simp [Rule.eval, spell, e, comp], by simpa using h⟩
    · obtain ⟨a, b, e, h⟩ := ih 0 Nat.zero_lt_two rfl
      obtain ⟨c, d, e', h'⟩ := ih 1 Nat.one_lt_two rfl
      refine ⟨a ++ c, d ++ b, by simp [Rule.eval, spell, e, e', comp], ?_⟩
      have : disp (a ++ c) + disp (d ++ b) = disp a + disp b + (disp c + disp d) := by
        simp only [disp_append]; abel
      rw [this, h, h', add_zero]
    · obtain ⟨a, b, e, h⟩ := ih 0 Nat.zero_lt_two rfl
      obtain ⟨c, d, e', h'⟩ := ih 1 Nat.one_lt_two rfl
      refine ⟨a ++ c ++ b, d, by simp [Rule.eval, spell, e, e', comp], ?_⟩
      have : disp (a ++ c ++ b) + disp d = disp a + disp b + (disp c + disp d) := by
        simp only [disp_append]; abel
      rw [this, h, h', add_zero]
    · obtain ⟨a, b, e, h⟩ := ih 0 Nat.zero_lt_two rfl
      obtain ⟨c, d, e', h'⟩ := ih 1 Nat.one_lt_two rfl
      refine ⟨a, c ++ b ++ d, by simp [Rule.eval, spell, e, e', comp], ?_⟩
      have : disp a + disp (c ++ b ++ d) = disp a + disp b + (disp c + disp d) := by
        simp only [disp_append]; abel
      rw [this, h, h', add_zero]
    · obtain ⟨a, b, e, h'⟩ := ih 0 Nat.one_pos rfl
      refine ⟨p :: a ++ [q], r :: b, by simp [Rule.eval, spell, e, comp], ?_⟩
      have : disp (p :: a ++ [q]) + disp (r :: b) = vec p + vec q + vec r + (disp a + disp b) := by
        simp only [disp_append, disp_cons, disp_nil]; abel
      rw [this, letters_sum h, h', add_zero]
    · obtain ⟨a, b, e, h'⟩ := ih 0 Nat.one_pos rfl
      refine ⟨p :: a ++ [q], b ++ [r], by simp [Rule.eval, spell, e, comp], ?_⟩
      have : disp (p :: a ++ [q]) + disp (b ++ [r]) = vec p + vec q + vec r + (disp a + disp b) := by
        simp only [disp_append, disp_cons, disp_nil]; abel
      rw [this, letters_sum h, h', add_zero]
    · obtain ⟨a, b, e, h'⟩ := ih 0 Nat.one_pos rfl
      refine ⟨p :: a, q :: b ++ [r], by simp [Rule.eval, spell, e, comp], ?_⟩
      have : disp (p :: a) + disp (q :: b ++ [r]) = vec p + vec q + vec r + (disp a + disp b) := by
        simp only [disp_append, disp_cons, disp_nil]; abel
      rw [this, letters_sum h, h', add_zero]
    · obtain ⟨a, b, e, h'⟩ := ih 0 Nat.one_pos rfl
      refine ⟨a ++ [p], q :: b ++ [r], by simp [Rule.eval, spell, e, comp], ?_⟩
      have : disp (a ++ [p]) + disp (q :: b ++ [r]) = vec p + vec q + vec r + (disp a + disp b) := by
        simp only [disp_append, disp_cons, disp_nil]; abel
      rw [this, letters_sum h, h', add_zero]

/-! ### Every balanced pair is derived -/

abbrev Inv (x y : Word3) : Prop := Der G (some ()) [x, y]

theorem apply_one {body : List (List (Sym (Fin 3)))} {a b : Word3}
    (hr : R (some ()) ⟨1, fun _ => some (), body⟩) (h : Inv a b) :
    Der G (some ()) (body.map (spell fun _ => [a, b])) :=
  Der.node (G := G) hr (fun _ => [a, b]) fun _ _ => h

theorem apply_two {body : List (List (Sym (Fin 3)))} {a b c d : Word3}
    (hr : R (some ()) ⟨2, fun _ => some (), body⟩) (h : Inv a b) (h' : Inv c d) :
    Der G (some ()) (body.map (spell fun i => if i = 0 then [a, b] else [c, d])) :=
  Der.node (G := G) hr _ (two_children (by simpa using h) (by simpa using h'))

theorem complete : ∀ (n : ℕ) (x y : Word3), x.length + y.length = n → disp x + disp y = 0 → Inv x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih' : ∀ x y : Word3, x.length + y.length < n → disp x + disp y = 0 → Inv x y :=
      fun x y h => ih _ h x y rfl
    -- both words nonempty
    have main : ∀ x y : Word3, x.length + y.length = n → x ≠ [] → y ≠ [] → disp x + disp y = 0 →
        Inv x y := by
      intro x y hn nx ny hs
      rcases decompose nx ny hs with ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h1, h2⟩ | ⟨α, β, γ, e, hβ, h, h1⟩ |
        ⟨α, β, γ, e, hβ, h, h1⟩ | ⟨p, q, r, h1, h2, h3, h⟩
      · have l1 : x₁.length + y₂.length ≠ 0 := fun h0 => h1
          ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        have l2 : x₂.length + y₁.length ≠ 0 := fun h0 => h2
          ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        simp only [List.length_append] at hn
        have h' : disp x₂ + disp y₁ = 0 := by
          have : disp x₂ + disp y₁ = disp (x₁ ++ x₂) + disp (y₁ ++ y₂) - (disp x₁ + disp y₂) := by
            simp only [disp_append]; abel
          rw [this, hs, h, sub_zero]
        simpa [spell, comp] using apply_two .cross (ih' x₁ y₂ (by omega) h) (ih' x₂ y₁ (by omega) h')
      · have l1 : α.length + γ.length ≠ 0 := fun h0 => h1
          ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        have l2 := List.length_pos_of_ne_nil ny
        have l3 := List.length_pos_of_ne_nil hβ
        have h' : disp α + disp γ = 0 := by
          have : disp α + disp γ = disp x - disp β := by rw [e]; simp only [disp_append]; abel
          rw [this, h, sub_self]
        rw [e] at hn
        simp only [List.length_append] at hn
        have := apply_two .left (ih' α γ (by omega) h') (ih' β y (by omega) (by rw [h]; exact hs))
        rw [e]; simpa [spell, comp] using this
      · have l1 : α.length + γ.length ≠ 0 := fun h0 => h1
          ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        have l2 := List.length_pos_of_ne_nil nx
        have l3 := List.length_pos_of_ne_nil hβ
        have h' : disp α + disp γ = 0 := by
          have : disp α + disp γ = disp y - disp β := by rw [e]; simp only [disp_append]; abel
          rw [this, h, sub_self]
        rw [e] at hn
        simp only [List.length_append] at hn
        have := apply_two .right (ih' x β (by omega) (by rw [h]; exact hs)) (ih' α γ (by omega) h')
        rw [e]; simpa [spell, comp] using this
      · have h0 := letters_sum ⟨h1, h2, h3⟩
        have key : ∀ u w : Word3, disp x + disp y = vec p + vec q + vec r + (disp u + disp w) →
            disp u + disp w = 0 := fun u w e => by
          rwa [hs, h0, zero_add, eq_comm] at e
        rcases h with ⟨u, w, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ <;>
          simp only [List.length_append, List.length_cons, List.length_nil] at hn
        · have h' := key u w (by simp only [disp_append, disp_cons, disp_nil]; abel)
          simpa [spell, comp] using apply_one (.ends₁ p q r ⟨h1, h2, h3⟩) (ih' u w (by omega) h')
        · have h' := key u w (by simp only [disp_append, disp_cons, disp_nil]; abel)
          simpa [spell, comp] using apply_one (.ends₂ p q r ⟨h1, h2, h3⟩) (ih' u w (by omega) h')
        · have h' := key u w (by simp only [disp_append, disp_cons, disp_nil]; abel)
          simpa [spell, comp] using apply_one (.ends₃ p q r ⟨h1, h2, h3⟩) (ih' u w (by omega) h')
        · have h' := key u w (by simp only [disp_append, disp_cons, disp_nil]; abel)
          simpa [spell, comp] using apply_one (.ends₄ p q r ⟨h1, h2, h3⟩) (ih' u w (by omega) h')
    intro x y hn hs
    -- one letter alone is not balanced
    have single : ∀ s : Fin 3, vec s ≠ 0 := by decide
    rcases eq_or_ne x [] with rfl | nx
    · rcases y with _ | ⟨s, _ | ⟨t, y⟩⟩
      · exact Der.node (G := G) .nil (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
      · exact absurd (by simpa using hs) (single s)
      · have := main [s] (t :: y) (by simp at hn ⊢; omega) (by simp) (by simp) (by simpa using hs)
        simpa [spell, comp] using apply_one .toRight this
    · rcases eq_or_ne y [] with rfl | ny
      · rcases x with _ | ⟨s, _ | ⟨t, x⟩⟩
        · exact absurd rfl nx
        · exact absurd (by simpa using hs) (single s)
        · have := main [s] (t :: x) (by simp at hn ⊢; omega) (by simp) (by simp) (by simpa using hs)
          simpa [spell, comp] using apply_one .toLeft this
      · exact main x y hn nx ny hs

/-- The pairs derived from the second nonterminal are exactly the balanced pairs. -/
theorem inv_iff (x y : Word3) : Inv x y ↔ disp x + disp y = 0 := by
  refine ⟨fun h => ?_, complete _ x y rfl⟩
  obtain ⟨a, b, e, h'⟩ := sound h rfl
  obtain ⟨e1, e⟩ := List.cons.inj e
  rw [e1, (List.cons.inj e).1]; exact h'

theorem disp_count (w : Word3) :
    disp w = ((w.count 0 : ℤ) - w.count 2, (w.count 1 : ℤ) - w.count 2) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [disp_cons, ih]
    fin_cases s <;> simp [List.count_cons, Prod.ext_iff] <;> omega

theorem mem_mix (w : Word3) : w ∈ mixList ↔ disp w = 0 := by
  rw [disp_count, Prod.ext_iff]
  change _ ∧ _ ↔ _ ∧ _
  simp only [Prod.fst_zero, Prod.snd_zero]
  omega

/-- Salvati: MIX has an MCFG of fan-out two. This one has rank two. -/
theorem lang_eq : lang G = mixList := by
  ext w
  rw [mem_mix]
  constructor
  · intro h
    have h : Der G none [w] := h
    generalize hX : (none : Option Unit) = X at h
    generalize hy : [w] = y at h
    cases h with
    | node hr ys kids =>
      rcases hr with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · obtain ⟨a, b, e, h⟩ := sound (kids 0 Nat.one_pos) rfl
        have : w = a ++ b := by simpa [Rule.eval, spell, e, comp] using hy
        rw [this, disp_append, h]
      all_goals simp at hX
  · intro h
    have h1 : Inv w [] := (inv_iff _ _).mpr (by simpa using h)
    have := Der.node (G := G) (.start) (fun _ => [w, []]) fun _ _ => h1
    change Der G none [w]
    simpa [Rule.eval, spell, comp] using this

theorem fan_le (X : Option Unit) : G.fan X ≤ 2 := by
  simp only [G]; split_ifs <;> omega

theorem rank_le {X r} (h : (X, r) ∈ G.rules) : r.rank ≤ 2 := by
  have h : R X r := h
  cases h <;> simp

theorem trim : Trim G := by
  have h0 : Inv [] [] := (inv_iff _ _).mpr (by simp)
  constructor
  · rintro (_ | _)
    · exact ⟨_, .root⟩
    · exact ⟨_, Ctx.step (G := G) .root R.start (i := 0) Nat.one_pos (fun _ => [])
        fun j hj h => absurd (Nat.lt_one_iff.mp hj) h⟩
  · rintro (_ | _)
    · exact ⟨_, Der.node (G := G) (.start) (fun _ => [[], []]) fun _ _ => h0⟩
    · exact ⟨_, h0⟩

theorem rules_finite : G.rules.Finite := by
  let S := Fin 3 × Fin 3 × Fin 3
  let f : (Fin 7 ⊕ Fin 4 × S) → Option Unit × Rule (Fin 3) (Option Unit)
    | .inl i => ![(none, ⟨1, fun _ => some (), [[v 0 0, v 0 1]]⟩),
        (some (), ⟨0, fun _ => some (), [[], []]⟩),
        (some (), ⟨1, fun _ => some (), [[v 0 0, v 0 1], []]⟩),
        (some (), ⟨1, fun _ => some (), [[], [v 0 0, v 0 1]]⟩),
        (some (), ⟨2, fun _ => some (), [[v 0 0, v 1 0], [v 1 1, v 0 1]]⟩),
        (some (), ⟨2, fun _ => some (), [[v 0 0, v 1 0, v 0 1], [v 1 1]]⟩),
        (some (), ⟨2, fun _ => some (), [[v 0 0], [v 1 0, v 0 1, v 1 1]]⟩)] i
    | .inr (i, p, q, r) => (some (), ⟨1, fun _ => some (),
        ![[[l p, v 0 0, l q], [l r, v 0 1]], [[l p, v 0 0, l q], [v 0 1, l r]],
          [[l p, v 0 0], [l q, v 0 1, l r]], [[v 0 0, l p], [l q, v 0 1, l r]]] i⟩)
  refine (Set.finite_range f).subset ?_
  rintro ⟨X, r⟩ (_ | _ | _ | _ | _ | _ | _ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩)
  · exact ⟨.inl 0, rfl⟩
  · exact ⟨.inl 1, rfl⟩
  · exact ⟨.inl 2, rfl⟩
  · exact ⟨.inl 3, rfl⟩
  · exact ⟨.inl 4, rfl⟩
  · exact ⟨.inl 5, rfl⟩
  · exact ⟨.inl 6, rfl⟩
  · exact ⟨.inr (0, p, q, r), rfl⟩
  · exact ⟨.inr (1, p, q, r), rfl⟩
  · exact ⟨.inr (2, p, q, r), rfl⟩
  · exact ⟨.inr (3, p, q, r), rfl⟩

theorem mix_promise {S : Type*} [Semigroup S] (s : PosWord (Fin 3) →ₙ* S) (h : ℕ) :
    mixList ∈ Promise s h := by
  rw [promise_iff]
  intro d _ _
  have e : words mixList = SecondHole.mix 0 1 2 := by
    ext w
    simp only [SecondHole.mix, FreeMonoid.count_apply]
    exact Iff.rfl
  rw [e]
  exact SecondHole.mix_every_typing s 0 1 2 d

/-- After Proposition 8.2: for every typing and every number of holes MIX belongs to the class with
fan-out two, and it does not belong to the class with fan-out one. -/
theorem mix_target {S : Type} [Semigroup S] (s : PosWord (Fin 3) →ₙ* S) (h : ℕ) :
    mixList ∈ Cls s 2 h ∧ mixList ∉ Cls s 1 h := by
  constructor
  · exact ⟨mix_promise s h, _, inferInstance, G, rules_finite.toFinset,
      fun x => rules_finite.mem_toFinset.symm, trim, fan_le, lang_eq⟩
  · intro hm
    obtain ⟨N, _, C, hC⟩ := cls_context_free hm
    exact mix_not_context_free C hC

end P13.Mix
