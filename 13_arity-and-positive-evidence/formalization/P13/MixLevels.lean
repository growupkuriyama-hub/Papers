import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Closed paths in the triangular lattice, and in its quotient by a group H of translations. The three
letters are the steps a = (1,0), b = (0,1), c = (-1,-1). A path gives an integer to every triangle, its
winding number. The numbers on the two sides of an edge differ by the number of passages through that
edge. If a closed path visits no vertex twice, only two consecutive numbers occur. This replaces the
Jordan curve theorem in Salvati's proof that MIX has an MCFG of fan-out two. -/
namespace P13.Mix

abbrev V := ℤ × ℤ
abbrev Word3 := List (Fin 3)

def vec : Fin 3 → V := ![(1, 0), (0, 1), (-1, -1)]

@[simp] theorem vec0 : vec 0 = (1, 0) := rfl
@[simp] theorem vec1 : vec 1 = (0, 1) := rfl
@[simp] theorem vec2 : vec 2 = (-1, -1) := rfl

/-- The end point of the path of a word that starts at the origin. -/
def disp : Word3 → V
  | [] => 0
  | s :: w => vec s + disp w

@[simp] theorem disp_nil : disp [] = 0 := rfl
@[simp] theorem disp_cons (s : Fin 3) (w : Word3) : disp (s :: w) = vec s + disp w := rfl

@[simp] theorem disp_append (u v : Word3) : disp (u ++ v) = disp u + disp v := by
  induction u with
  | nil => simp
  | cons s u ih => simp [ih, add_assoc]

/-- g is constant along H and counts, on each row, the position of a ray. -/
structure Gauge (H : AddSubgroup V) (g : V → ℤ) : Prop where
  step : ∀ w ∈ H, g w = g (w - (1, 0)) + 1
  flat : ∀ w ∉ H, g w = g (w - (1, 0))
  per : ∀ w, ∀ h ∈ H, g (w + h) = g w

open Classical in
/-- Number of passages through the edge that leaves z by the letter t. -/
noncomputable def pass (H : AddSubgroup V) : V → Word3 → V → Fin 3 → ℤ
  | _, [], _, _ => 0
  | v, s :: w, z, t => (if s = t ∧ z - v ∈ H then 1 else 0) + pass H (v + vec s) w z t

/-- The number of the triangle z, z+a, z+a+b. -/
def up (g : V → ℤ) : V → Word3 → V → ℤ
  | _, [], _ => 0
  | v, s :: w, z => ![0, -g (z - v), g (z - v + (1, 1))] s + up g (v + vec s) w z

/-- The number of the triangle z, z+b, z+a+b. -/
def dn (g : V → ℤ) : V → Word3 → V → ℤ
  | _, [], _ => 0
  | v, s :: w, z => ![0, -g (z - v), g (z - v + (0, 1))] s + dn g (v + vec s) w z

section
variable {H : AddSubgroup V} {g : V → ℤ}

theorem gauge_ite (hg : Gauge H g) (w : V) [Decidable (w ∈ H)] :
    g w = g (w - (1, 0)) + if w ∈ H then 1 else 0 := by
  split_ifs with h
  · exact hg.step w h
  · rw [add_zero]; exact hg.flat w h

/-- Left and right side of the edges by the letter a. -/
theorem edge_a (hg : Gauge H g) (w : Word3) : ∀ v z,
    up g v w z - dn g v w (z - (0, 1)) = pass H v w z 0 + g (z - (v + disp w)) - g (z - v) := by
  classical
  induction w with
  | nil => intro v z; simp [up, dn, pass]
  | cons s w ih =>
    intro v z
    have h := ih (v + vec s) z
    simp only [up, dn, pass, disp_cons, ← add_assoc]
    have e : ![0, -g (z - v), g (z - v + (1, 1))] s - ![0, -g (z - (0, 1) - v), g (z - (0, 1) - v + (0, 1))] s =
        (if s = 0 ∧ z - v ∈ H then 1 else 0) + g (z - (v + vec s)) - g (z - v) := by
      have h1 := gauge_ite hg (z - v)
      fin_cases s
      · have e1 : z - (v + (1, 0)) = z - v - (1, 0) := by abel
        simp only [Fin.zero_eta, Matrix.cons_val_zero, vec0, true_and, e1]
        linarith
      · have e1 : z - (v + (0, 1)) = z - (0, 1) - v := by abel
        simp [e1]; ring
      · have e1 : z - (0, 1) - v + (0, 1) = z - v := by abel
        have e2 : z - (v + (-1, -1)) = z - v + (1, 1) := by ext <;> simp <;> ring
        simp [e1, e2]
    linarith

/-- The edges by the letter b. -/
theorem edge_b (hg : Gauge H g) (w : Word3) : ∀ v z,
    up g v w (z - (1, 0)) - dn g v w z = pass H v w z 1 := by
  classical
  induction w with
  | nil => intro v z; simp [up, dn, pass]
  | cons s w ih =>
    intro v z
    have h := ih (v + vec s) z
    simp only [up, dn, pass]
    have e : ![0, -g (z - (1, 0) - v), g (z - (1, 0) - v + (1, 1))] s - ![0, -g (z - v), g (z - v + (0, 1))] s =
        (if s = 1 ∧ z - v ∈ H then 1 else 0) := by
      have h1 := gauge_ite hg (z - v)
      fin_cases s
      · simp
      · have e1 : z - (1, 0) - v = z - v - (1, 0) := by abel
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, true_and, e1]
        linarith
      · have e1 : z - (1, 0) - v + (1, 1) = z - v + (0, 1) := by ext <;> simp; ring
        simp only [Fin.reduceFinMk, Matrix.cons_val, e1, sub_self]
        simp
    linarith

/-- The edges by the letter c. -/
theorem edge_c (hg : Gauge H g) (w : Word3) : ∀ v z,
    up g v w (z + (-1, -1)) - dn g v w (z + (-1, -1)) = pass H v w z 2 := by
  classical
  induction w with
  | nil => intro v z; simp [up, dn, pass]
  | cons s w ih =>
    intro v z
    have h := ih (v + vec s) z
    simp only [up, dn, pass]
    have e : ![0, -g (z + (-1, -1) - v), g (z + (-1, -1) - v + (1, 1))] s -
        ![0, -g (z + (-1, -1) - v), g (z + (-1, -1) - v + (0, 1))] s =
        (if s = 2 ∧ z - v ∈ H then 1 else 0) := by
      have h1 := gauge_ite hg (z - v)
      fin_cases s
      · simp
      · simp
      · have e1 : z + (-1, -1) - v + (1, 1) = z - v := by ext <;> simp <;> ring
        have e2 : z + (-1, -1) - v + (0, 1) = z - v - (1, 0) := by ext <;> simp <;> ring
        simp only [Fin.reduceFinMk, Matrix.cons_val, true_and, e1, e2]
        linarith
    linarith

theorem pass_append (α β : Word3) : ∀ v z t,
    pass H v (α ++ β) z t = pass H v α z t + pass H (v + disp α) β z t := by
  induction α with
  | nil => intro v z t; simp [pass]
  | cons s α ih => intro v z t; simp only [List.cons_append, pass, ih, disp_cons, add_assoc]

theorem pass_nonneg (w : Word3) : ∀ v z t, 0 ≤ pass H v w z t := by
  induction w with
  | nil => intro v z t; simp [pass]
  | cons s w ih =>
    intro v z t
    have := ih (v + vec s) z t
    simp only [pass]; split_ifs <;> omega

theorem pass_zero {w : Word3} {z : V} {t : Fin 3} : ∀ {v : V},
    (∀ α β, w = α ++ t :: β → z - (v + disp α) ∉ H) → pass H v w z t = 0 := by
  induction w with
  | nil => intro v _; simp [pass]
  | cons s w ih =>
    intro v h
    simp only [pass]
    rw [ih fun α β e => ?_, if_neg]
    · rfl
    · rintro ⟨rfl, h1⟩
      exact h [] w rfl (by simpa using h1)
    · have := h (s :: α) β (by rw [e]; rfl)
      rwa [disp_cons, ← add_assoc] at this

theorem pass_pos {w : Word3} {z : V} {t : Fin 3} {v : V} (h : pass H v w z t ≠ 0) :
    ∃ α β, w = α ++ t :: β ∧ z - (v + disp α) ∈ H := by
  by_contra hn
  push_neg at hn
  exact h (pass_zero fun α β e => hn α β e)

theorem up_per (hg : Gauge H g) (w : Word3) : ∀ v z, ∀ h ∈ H, up g v w (z + h) = up g v w z := by
  induction w with
  | nil => intro v z h _; rfl
  | cons s w ih =>
    intro v z h hh
    have e1 : z + h - v = z - v + h := by abel
    have e2 : z + h - v + (1, 1) = z - v + (1, 1) + h := by abel
    simp only [up, ih _ z h hh, e2, hg.per _ h hh]
    rw [e1, hg.per _ h hh]

theorem dn_per (hg : Gauge H g) (w : Word3) : ∀ v z, ∀ h ∈ H, dn g v w (z + h) = dn g v w z := by
  induction w with
  | nil => intro v z h _; rfl
  | cons s w ih =>
    intro v z h hh
    have e1 : z + h - v = z - v + h := by abel
    have e2 : z + h - v + (0, 1) = z - v + (0, 1) + h := by abel
    simp only [dn, ih _ z h hh, e2, hg.per _ h hh]
    rw [e1, hg.per _ h hh]

/-- The path returns to no vertex modulo H, apart from its end. -/
def Simple (H : AddSubgroup V) (w : Word3) : Prop :=
  ∀ α β γ, w = α ++ β ++ γ → β ≠ [] → disp β ∈ H → α = [] ∧ γ = []

/-- The number on the left of the edge that leaves z by t. -/
def lft (g : V → ℤ) (v : V) (w : Word3) (z : V) : Fin 3 → ℤ :=
  ![up g v w z, up g v w (z - (1, 0)), up g v w (z + (-1, -1))]

def rgt (g : V → ℤ) (v : V) (w : Word3) (z : V) : Fin 3 → ℤ :=
  ![dn g v w (z - (0, 1)), dn g v w z, dn g v w (z + (-1, -1))]

theorem edge (hg : Gauge H g) {w : Word3} (hw : disp w ∈ H) (v z : V) (t : Fin 3) :
    lft g v w z t - rgt g v w z t = pass H v w z t := by
  fin_cases t
  · have h := edge_a hg w v z
    have e : z - v = z - (v + disp w) + disp w := by abel
    rw [e, hg.per _ _ hw] at h
    change up g v w z - dn g v w (z - (0, 1)) = pass H v w z 0
    linarith
  · exact edge_b hg w v z
  · exact edge_c hg w v z

theorem lft_per (hg : Gauge H g) (w : Word3) (v z h : V) (hh : h ∈ H) (t : Fin 3) :
    lft g v w (z + h) t = lft g v w z t := by
  have e1 : z + h - (1, 0) = z - (1, 0) + h := by abel
  have e2 : z + h + (-1, -1) = z + (-1, -1) + h := by abel
  simp only [lft, e1, e2, up_per hg w _ _ h hh]

/-- At a vertex of a simple closed path only its own letter leaves. -/
theorem pass_out {α β : Word3} {s : Fin 3} (hs : Simple H (α ++ s :: β)) (v : V) (t : Fin 3) :
    pass H v (α ++ s :: β) (v + disp α) t = if t = s then 1 else 0 := by
  rw [pass_append]
  simp only [pass]
  rw [pass_zero (w := α), pass_zero (w := β)]
  · simp [eq_comm, H.zero_mem]
  · intro β₁ β₂ e h
    have h1 : disp (s :: β₁) ∈ H := by
      have := H.neg_mem h
      have e2 : -(v + disp α - (v + disp α + vec s + disp β₁)) = disp (s :: β₁) := by
        simp only [disp_cons]; abel
      rwa [e2] at this
    exact absurd (hs α (s :: β₁) (t :: β₂) (by simp [e]) (by simp) h1).2 (by simp)
  · intro α₁ α₂ e h
    have h1 : disp (t :: α₂) ∈ H := by
      have e2 : v + disp α - (v + disp α₁) = disp (t :: α₂) := by rw [e, disp_append]; abel
      rwa [e2] at h
    exact absurd (hs α₁ (t :: α₂) (s :: β) (by simp [e]) (by simp) h1).2 (by simp)

/-- At a vertex of a simple closed path only its own letter arrives. -/
theorem pass_in {α β : Word3} {s : Fin 3} (hs : Simple H (α ++ s :: β)) (v : V) (t : Fin 3) :
    pass H v (α ++ s :: β) (v + disp α + vec s - vec t) t = if t = s then 1 else 0 := by
  rw [pass_append]
  simp only [pass]
  rw [pass_zero (w := α), pass_zero (w := β)]
  · by_cases h : t = s
    · subst h; simp [H.zero_mem]
    · simp [h, Ne.symm h]
  · intro β₁ β₂ e h
    have h1 : disp (β₁ ++ [t]) ∈ H := by
      have := H.neg_mem h
      have e2 : -(v + disp α + vec s - vec t - (v + disp α + vec s + disp β₁)) = disp (β₁ ++ [t]) := by
        simp only [disp_append, disp_cons, disp_nil]; abel
      rwa [e2] at this
    exact absurd (hs (α ++ [s]) (β₁ ++ [t]) β₂ (by simp [e]) (by simp) h1).1 (by simp)
  · intro α₁ α₂ e h
    have h1 : disp (α₂ ++ [s]) ∈ H := by
      have e2 : v + disp α + vec s - vec t - (v + disp α₁) = disp (α₂ ++ [s]) := by
        rw [e]; simp only [disp_append, disp_cons, disp_nil]; abel
      rwa [e2] at h
    exact absurd (hs (α₁ ++ [t]) (α₂ ++ [s]) β (by simp [e]) (by simp) h1).1 (by simp)

/-- Around a vertex: what enters the part of the plane above a level leaves it. -/
theorem around (F : ℤ → ℤ) (v : V) (w : Word3) (z : V) :
    ∑ t : Fin 3, (F (lft g v w z t) - F (rgt g v w z t)) =
      ∑ t : Fin 3, (F (lft g v w (z - vec t) t) - F (rgt g v w (z - vec t) t)) := by
  have e1 : z - (0, 1) - (1, 0) = z + (-1, -1) := by ext <;> simp <;> ring
  have e2 : z - (1, 0) - (0, 1) = z + (-1, -1) := by ext <;> simp <;> ring
  have e3 : z - (-1, -1) + (-1, -1) = z := by abel
  simp only [Fin.sum_univ_three, lft, rgt, vec0, vec1, vec2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e1, e2, e3]
  ring

/-- The number on the left stays the same along the path. -/
theorem lft_const (hg : Gauge H g) {w : Word3} (hw : disp w ∈ H) (hs : Simple H w) (v : V) :
    ∃ j, ∀ α s β, w = α ++ s :: β → lft g v w (v + disp α) s = j := by
  cases w with
  | nil => exact ⟨0, fun α s β h => by simp at h⟩
  | cons s₀ w₀ =>
    refine ⟨lft g v (s₀ :: w₀) v s₀, fun α => ?_⟩
    induction α using List.reverseRecOn with
    | nil =>
      intro s β h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      simp
    | append_singleton α s' ih =>
      intro s β h
      have h' : s₀ :: w₀ = α ++ s' :: (s :: β) := by simpa using h
      have h1 := ih s' (s :: β) h'
      generalize hW : s₀ :: w₀ = W at *
      set j := lft g v W v s₀
      set z := v + disp (α ++ [s']) with hz
      have hz' : z = v + disp α + vec s' := by simp [hz, add_assoc]
      have pout : ∀ t, pass H v W z t = if t = s then 1 else 0 := fun t => by
        rw [h] at hs ⊢; exact pass_out hs v t
      have pin : ∀ t, pass H v W (z - vec t) t = if t = s' then 1 else 0 := fun t => by
        rw [hz']; rw [h'] at hs ⊢; exact pass_in hs v t
      have hc := around (g := g) (fun x => if j ≤ x then 1 else 0) v W z
      have o : ∀ t, t ≠ s → lft g v W z t = rgt g v W z t := fun t ht => by
        have := edge hg hw v z t; rw [pout t, if_neg ht] at this; omega
      have i : ∀ t, t ≠ s' → lft g v W (z - vec t) t = rgt g v W (z - vec t) t := fun t ht => by
        have := edge hg hw v (z - vec t) t; rw [pin t, if_neg ht] at this; omega
      rw [Finset.sum_eq_single s (fun t _ ht => by rw [o t ht, sub_self]) (by simp),
        Finset.sum_eq_single s' (fun t _ ht => by rw [i t ht, sub_self]) (by simp)] at hc
      have a1 := edge hg hw v z s
      have a2 := edge hg hw v (z - vec s') s'
      rw [pout s, if_pos rfl] at a1
      rw [pin s', if_pos rfl] at a2
      have a3 : z - vec s' = v + disp α := by rw [hz']; abel
      rw [a3] at a2 hc
      rw [h1] at a2 hc
      split_ifs at hc <;> omega

/-- A simple closed path has only two consecutive numbers. -/
theorem two_values (hg : Gauge H g) {w : Word3} (hw : disp w ∈ H) (hs : Simple H w) (v : V) :
    ∃ j, (∀ z, up g v w z = j ∨ up g v w z = j - 1) ∧ ∀ z, dn g v w z = j ∨ dn g v w z = j - 1 := by
  cases w with
  | nil => exact ⟨0, fun z => Or.inl rfl, fun z => Or.inl rfl⟩
  | cons s₀ w₀ =>
    generalize hW : s₀ :: w₀ = W at *
    obtain ⟨j, hj⟩ := lft_const hg hw hs v
    let Q : ℤ → Prop := fun x => x = j ∨ x = j - 1
    -- the numbers on both sides of an edge are in Q together
    have key : ∀ z t, Q (lft g v W z t) ↔ Q (rgt g v W z t) := by
      intro z t
      have h1 := edge hg hw v z t
      by_cases h : pass H v W z t = 0
      · rw [show lft g v W z t = rgt g v W z t by omega]
      · obtain ⟨α, β, e, hz⟩ := pass_pos h
        have h2 : lft g v W z t = j := by
          have := lft_per hg W v (v + disp α) _ hz t
          rw [show v + disp α + (z - (v + disp α)) = z by abel, hj α t β e] at this
          exact this
        have h3 : pass H v W z t = 1 := by
          have h4 := edge hg hw v (v + disp α) t
          have h5 := lft_per hg W v (v + disp α) _ hz t
          have h6 : rgt g v W z t = rgt g v W (v + disp α) t := by
            have e0 : z = v + disp α + (z - (v + disp α)) := by abel
            have e1 : z - (0, 1) = v + disp α - (0, 1) + (z - (v + disp α)) := by abel
            have e2 : z + (-1, -1) = v + disp α + (-1, -1) + (z - (v + disp α)) := by abel
            have d0 := dn_per hg W v (v + disp α) _ hz
            have d1 := dn_per hg W v (v + disp α - (0, 1)) _ hz
            have d2 := dn_per hg W v (v + disp α + (-1, -1)) _ hz
            rw [← e0] at d0; rw [← e1] at d1; rw [← e2] at d2
            simp only [rgt, d0, d1, d2]
          have h7 : pass H v W (v + disp α) t = 1 := by
            have := hs; rw [e] at this ⊢; simpa using pass_out this v t
          rw [show v + disp α + (z - (v + disp α)) = z by abel] at h5
          omega
        constructor
        · intro _; right; omega
        · intro _; left; exact h2
    have k0 : ∀ z, Q (up g v W z) ↔ Q (dn g v W z) := by
      intro z
      have := key (z - (-1, -1)) 2
      simp only [lft, rgt, Matrix.cons_val] at this
      rwa [show z - (-1, -1) + (-1, -1) = z by abel] at this
    have k1 : ∀ z, Q (up g v W z) ↔ Q (up g v W (z - (0, 1))) := fun z =>
      (key z 0).trans (k0 _).symm
    have k2 : ∀ z, Q (up g v W (z - (1, 0))) ↔ Q (up g v W z) := fun z =>
      (key z 1).trans (k0 _).symm
    -- every triangle is reached from one of them
    have start : ∃ z, Q (up g v W z) := by
      have h1 := hj [] s₀ w₀ hW.symm
      fin_cases s₀
      · exact ⟨_, Or.inl h1⟩
      · exact ⟨_, Or.inl h1⟩
      · exact ⟨_, Or.inl h1⟩
    obtain ⟨z₀, hz₀⟩ := start
    have r1 : ∀ n : ℤ, Q (up g v W (z₀ + (n, 0))) := by
      intro n
      induction n using Int.induction_on with
      | hz => rw [show z₀ + ((0 : ℤ), (0 : ℤ)) = z₀ by ext <;> simp]; exact hz₀
      | hp i ih =>
        rw [← k2, show z₀ + ((i : ℤ) + 1, 0) - (1, 0) = z₀ + ((i : ℤ), 0) by ext <;> simp; ring]
        exact ih
      | hn i ih =>
        rw [← k2, show z₀ + (-(i : ℤ), 0) - (1, 0) = z₀ + (-(i : ℤ) - 1, 0) by ext <;> simp; ring] at ih
        exact ih
    have r2 : ∀ m n : ℤ, Q (up g v W (z₀ + (n, m))) := by
      intro m n
      induction m using Int.induction_on with
      | hz => exact r1 n
      | hp i ih =>
        rw [k1, show z₀ + (n, (i : ℤ) + 1) - (0, 1) = z₀ + (n, (i : ℤ)) by ext <;> simp; ring]
        exact ih
      | hn i ih =>
        rw [k1, show z₀ + (n, -(i : ℤ)) - (0, 1) = z₀ + (n, -(i : ℤ) - 1) by ext <;> simp; ring] at ih
        exact ih
    have all : ∀ z, Q (up g v W z) := fun z => by
      have := r2 (z.2 - z₀.2) (z.1 - z₀.1)
      rwa [show z₀ + (z.1 - z₀.1, z.2 - z₀.2) = z by ext <;> simp] at this
    exact ⟨j, all, fun z => (k0 z).mp (all z)⟩

end
end P13.Mix
