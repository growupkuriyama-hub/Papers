import P13.MixWinding

/-! The decomposition of a pair of words whose concatenation has equally many a, b and c. A pair without
a decomposition gives a simple closed path in the plane, whose two parts are simple in the quotient by the
displacement P. The triangles next to the two end points give the sum of the winding numbers a value of
at least 2, but the two parts allow only -1, 0 and 1. This is the idea of Salvati's Theorem 1, with the
quotient in place of the complex exponential function. -/
namespace P13.Mix

open Finset

/-- No part with displacement zero. -/
def Tight (w : Word3) : Prop := ∀ α β γ, w = α ++ β ++ γ → disp β = 0 → β = []

/-- The pair (x,y) allows none of the decompositions into two smaller pairs. -/
structure Stuck (x y : Word3) : Prop where
  nx : x ≠ []
  ny : y ≠ []
  sum : disp x + disp y = 0
  cross : ∀ x₁ x₂ y₁ y₂, x = x₁ ++ x₂ → y = y₁ ++ y₂ → disp x₁ + disp y₂ = 0 →
    (x₁ = [] ∧ y₂ = []) ∨ (x₂ = [] ∧ y₁ = [])
  left : ∀ α β γ, x = α ++ β ++ γ → disp β = disp x → α = [] ∧ γ = []
  right : ∀ α β γ, y = α ++ β ++ γ → disp β = disp y → α = [] ∧ γ = []

/-- The four letters at the ends avoid the letter m. -/
def Avoid (m : Fin 3) (w : Word3) : Prop :=
  (∃ f w₀, w = f :: w₀ ∧ f ≠ m) ∧ ∃ w₀ l, w = w₀ ++ [l] ∧ l ≠ m

/-- Two triangles at a vertex of a simple closed path that comes and leaves by a or b. -/
theorem corner {W : Word3} (hW : disp W = 0) (z : V)
    (h1 : ∃ s, s ≠ 2 ∧ ∀ t, pass (⊥ : AddSubgroup V) 0 W z t = if t = s then 1 else 0)
    (h2 : pass (⊥ : AddSubgroup V) 0 W (z - vec 2) 2 = 0) :
    up ray 0 W (z - (1, 0)) - dn ray 0 W (z - (0, 1)) = 1 := by
  obtain ⟨s, hs, h1⟩ := h1
  have a := edge_a ray_gauge W 0 z
  have b := edge_b ray_gauge W 0 z
  have c := edge_c ray_gauge W 0 (z - vec 2)
  rw [hW, add_zero] at a
  rw [h2, vec2, sub_add_cancel] at c
  rw [h1] at a b
  fin_cases s
  · simp at a b; omega
  · simp at a b; omega
  · exact absurd rfl hs

theorem sum_ge_two {F : ℤ → ℤ} {K : ℕ} (hK : 1 ≤ K) (h : ∀ k, 0 ≤ F k) (h0 : F 0 = 1) (h1 : F 1 = 1) :
    2 ≤ ∑ k ∈ Icc (-K : ℤ) K, F k := by
  have hs : ({0, 1} : Finset ℤ) ⊆ Icc (-K : ℤ) K := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rw [mem_Icc]; omega
  have := Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ => h k
  rw [Finset.sum_pair (by decide), h0, h1] at this
  exact this

theorem tight_stuck_false {x y : Word3} (h : Stuck x y) (tx : Tight x) (ty : Tight y)
    (ax : Avoid 2 x) (ay : Avoid 2 y) (hP : (disp x).2 ≠ 0) : False := by
  set P := disp x with hPd
  have hy : disp y = (-1 : ℤ) • P := by rw [neg_one_zsmul]; exact (neg_eq_of_add_eq_zero_right h.sum).symm
  have hW : disp (x ++ y) = 0 := by rw [disp_append]; exact h.sum
  -- the two parts are simple in the quotient
  have sx : Simple (cyc P) x := simple_of_irreducible hP rfl tx h.left
  have hyn : disp y = -P := by rw [hy, neg_one_zsmul]
  have sy : Simple (cyc P) y := by
    have := simple_of_irreducible (P := -P) (w := y) (by simpa using hP) hyn ty
      fun α β γ e hβ => h.right α β γ e (by rw [hβ, hyn])
    have e : cyc (-P) = cyc P := AddSubgroup.zmultiples_neg
    rwa [e] at this
  -- the whole path is simple in the plane
  have sW : Simple (⊥ : AddSubgroup V) (x ++ y) := by
    intro α β γ e hne hβ
    have hβ := AddSubgroup.mem_bot.mp hβ
    rcases glue e with ⟨c', e1, _⟩ | ⟨a', e1, _⟩ | ⟨b₁, b₂, e1, e2, e3⟩
    · exact absurd (tx _ _ _ e1 hβ) hne
    · exact absurd (ty _ _ _ e1 hβ) hne
    · have hd : disp α + disp γ = 0 := by
        have h1 := h.sum
        rw [e2, e3] at h1
        rw [e1] at hβ
        simp only [disp_append] at h1 hβ
        have : disp α + disp γ = disp α + disp b₁ + (disp b₂ + disp γ) - (disp b₁ + disp b₂) := by abel
        rw [this, h1, hβ, sub_zero]
      rcases h.cross α b₁ b₂ γ e2 e3 hd with h2 | ⟨h2, h3⟩
      · exact h2
      · exact absurd (by rw [e1, h2, h3]; rfl) hne
  obtain ⟨⟨f, x₀, ef, hf⟩, x₁, l, el, hl⟩ := ax
  obtain ⟨⟨s₁, y₀, es, hs₁⟩, y₁, s₂, et, hs₂⟩ := ay
  -- the corners at both end points
  have c0 := corner hW 0
    ⟨f, hf, fun t => by
      have h1 := sW
      rw [ef, List.cons_append] at h1 ⊢
      simpa using pass_out (α := []) h1 0 t⟩
    (by
      have h1 := sW
      have e : x ++ y = (x ++ y₁) ++ s₂ :: [] := by rw [et]; simp
      have e2 : (0 : V) + disp (x ++ y₁) + vec s₂ = 0 := by
        rw [e] at hW; simpa [add_assoc] using hW
      rw [e] at h1 ⊢
      have := pass_in h1 0 2
      rw [e2, if_neg (Ne.symm hs₂)] at this
      exact this)
  have cP := corner hW P
    ⟨s₁, hs₁, fun t => by
      have h1 := sW
      rw [es] at h1 ⊢
      have := pass_out h1 0 t
      rwa [zero_add] at this⟩
    (by
      have h1 := sW
      have e : x ++ y = x₁ ++ l :: y := by rw [el]; simp
      have e2 : (0 : V) + disp x₁ + vec l = P := by rw [hPd, el]; simp
      rw [e] at h1 ⊢
      have := pass_in h1 0 2
      rw [e2, if_neg (Ne.symm hl)] at this
      exact this)
  -- the winding numbers
  obtain ⟨j, u, d⟩ := two_values ray_gauge (by rw [hW]; exact zero_mem _) sW 0
  obtain ⟨jx, ux, dx⟩ := two_values (rays_gauge hP) (mem_cyc.mpr ⟨1, one_zsmul _⟩) sx 0
  obtain ⟨jy, uy, dy⟩ := two_values (rays_gauge hP) (mem_cyc.mpr ⟨-1, hy.symm⟩) sy P
  obtain ⟨⟨z₁, x1⟩, z₂, x2⟩ := ends hP (k := 1) (one_zsmul P).symm (w := x) 0
  obtain ⟨⟨z₃, y1⟩, z₄, y2⟩ := ends hP hy P
  obtain ⟨M, hM⟩ := up_left ray_left (x ++ y) 0
  have hj := u (M, 0)
  rw [hM M le_rfl] at hj
  have a1 := ux z₁
  have a2 := ux z₂
  have a3 := uy z₃
  have a4 := uy z₄
  rw [x1] at a1
  rw [x2] at a2
  rw [y1] at a3
  rw [y2] at a4
  have hsg := sign_unit hP
  have b1 := u (0 - (1, 0))
  have b2 := d (0 - (0, 1))
  have b3 := u (P - (1, 0))
  have b4 := d (P - (0, 1))
  rcases hj with hj | hj
  · -- all numbers are 0 or -1
    obtain ⟨K₀, hK⟩ := dn_sum hP (x ++ y) 0 (0 - (0, 1))
    have h1 := hK (K₀ + 1) (by omega)
    have h2 := sum_ge_two (F := fun k => -dn ray 0 (x ++ y) (0 - (0, 1) + k • P)) (K := K₀ + 1) (by omega)
      (fun k => by have := d (0 - (0, 1) + k • P); beta_reduce; omega)
      (by beta_reduce; rw [zero_zsmul, add_zero]; omega)
      (by beta_reduce; rw [one_zsmul, show (0 : V) - (0, 1) + P = P - (0, 1) by abel]; omega)
    rw [Finset.sum_neg_distrib, h1, dn_append, zero_add, ← hPd] at h2
    have h3 := dx (0 - (0, 1))
    have h4 := dy (0 - (0, 1))
    rcases hsg with hs | hs <;> rw [hs] at a2 a4 <;> omega
  · -- all numbers are 0 or 1
    obtain ⟨K₀, hK⟩ := up_sum hP (x ++ y) 0 (0 - (1, 0))
    have h1 := hK (K₀ + 1) (by omega)
    have h2 := sum_ge_two (F := fun k => up ray 0 (x ++ y) (0 - (1, 0) + k • P)) (K := K₀ + 1) (by omega)
      (fun k => by have := u (0 - (1, 0) + k • P); beta_reduce; omega)
      (by beta_reduce; rw [zero_zsmul, add_zero]; omega)
      (by beta_reduce; rw [one_zsmul, show (0 : V) - (1, 0) + P = P - (1, 0) by abel]; omega)
    rw [h1, up_append, zero_add, ← hPd] at h2
    have h3 := ux (0 - (1, 0))
    have h4 := uy (0 - (1, 0))
    rcases hsg with hs | hs <;> rw [hs] at a2 a4 <;> omega

/-! ### Removing closed parts -/

inductive Erase : Word3 → Word3 → Prop
  | refl (w) : Erase w w
  | cut {α u β w} (h : disp u = 0) (h' : Erase (α ++ β) w) : Erase (α ++ u ++ β) w

theorem Erase.disp {w w' : Word3} (h : Erase w w') : disp w = disp w' := by
  induction h with
  | refl => rfl
  | cut h _ ih => rw [← ih]; simp [h]

theorem Erase.nil {w w' : Word3} (h : Erase w w') : w = [] → w' = [] := by
  induction h with
  | refl => exact id
  | cut _ _ ih => intro e; simp only [List.append_eq_nil_iff] at e; exact ih (by simp [e])

/-- A cut of the reduced word comes from a cut of the word. -/
theorem Erase.split {w w' : Word3} (h : Erase w w') : ∀ a b, w' = a ++ b →
    ∃ A B, w = A ++ B ∧ Erase A a ∧ Erase B b := by
  induction h with
  | refl w => intro a b e; exact ⟨a, b, e, .refl _, .refl _⟩
  | @cut α u β w h _ ih =>
    intro a b e
    obtain ⟨A, B, e1, e2, e3⟩ := ih a b e
    rcases List.append_eq_append_iff.mp e1 with ⟨c, e4, e5⟩ | ⟨c, e4, e5⟩
    · exact ⟨α ++ u ++ c, B, by rw [e5]; simp, .cut h (by rwa [← e4]), e3⟩
    · exact ⟨A, c ++ u ++ β, by rw [e4]; simp, e2, .cut h (by rwa [← e5])⟩

theorem Erase.head {w w' : Word3} (h : Erase w w') :
    (∀ u v, w = u ++ v → Mix.disp u = 0 → u = []) → w.head? = w'.head? := by
  induction h with
  | refl => exact fun _ => rfl
  | @cut α u β w h _ ih =>
    intro hn
    have h1 : α = [] → u = [] := fun ha => hn u β (by simp [ha]) h
    have h2 : (α ++ u ++ β).head? = (α ++ β).head? := by
      cases α with
      | nil => simp [h1 rfl]
      | cons f α => rfl
    rw [h2]
    refine ih fun p q e hp => ?_
    rcases List.append_eq_append_iff.mp e with ⟨c, e4, e5⟩ | ⟨c, e4, e5⟩
    · have := hn (α ++ u ++ c) q (by rw [e5]; simp) (by rw [← hp, e4]; simp [h])
      simp only [List.append_eq_nil_iff] at this
      simp [e4, this]
    · exact hn p (c ++ u ++ β) (by rw [e4]; simp) hp

theorem Erase.last {w w' : Word3} (h : Erase w w') :
    (∀ u v, w = u ++ v → Mix.disp v = 0 → v = []) → w.getLast? = w'.getLast? := by
  induction h with
  | refl => exact fun _ => rfl
  | @cut α u β w h _ ih =>
    intro hn
    have h1 : β = [] → u = [] := fun hb => hn α u (by simp [hb]) h
    have h2 : (α ++ u ++ β).getLast? = (α ++ β).getLast? := by
      rcases List.eq_nil_or_concat β with rfl | ⟨β', l, rfl⟩
      · simp [h1 rfl]
      · rw [List.concat_eq_append, ← List.append_assoc, ← List.append_assoc]; simp
    rw [h2]
    refine ih fun p q e hq => ?_
    rcases List.append_eq_append_iff.mp e with ⟨c, e4, e5⟩ | ⟨c, e4, e5⟩
    · exact hn (α ++ u ++ c) q (by rw [e5]; simp) hq
    · have := hn p (c ++ u ++ β) (by rw [e4]; simp) (by rw [← hq, e5]; simp [h])
      simp only [List.append_eq_nil_iff] at this
      simp [e5, this]

theorem erase_tight : ∀ (n : ℕ) (w : Word3), w.length = n → ∃ w', Erase w w' ∧ Tight w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn
    by_cases h : Tight w
    · exact ⟨w, .refl _, h⟩
    · unfold Tight at h
      push_neg at h
      obtain ⟨α, β, γ, rfl, h1, h2⟩ := h
      have := List.length_pos_of_ne_nil h2
      obtain ⟨w', h3, h4⟩ := ih (α ++ γ).length (by rw [← hn]; simp; omega) _ rfl
      exact ⟨w', .cut h1 h3, h4⟩

theorem Avoid.of_ends {m : Fin 3} {w w' : Word3} (h1 : w.head? = w'.head?) (h2 : w.getLast? = w'.getLast?)
    (h : Avoid m w) : Avoid m w' := by
  obtain ⟨⟨f, u, rfl, hf⟩, v, l, e, hl⟩ := h
  rw [e, List.getLast?_append] at h2
  constructor
  · cases w' with
    | nil => simp at h1
    | cons f' u' =>
      obtain rfl : f = f' := by simpa using h1
      exact ⟨f, u', rfl, hf⟩
  · rcases List.eq_nil_or_concat w' with rfl | ⟨v', l', rfl⟩
    · simp at h2
    · obtain rfl : l = l' := by simpa using h2
      exact ⟨v', l, by simp, hl⟩

theorem Stuck.erase {x y x' y' : Word3} (h : Stuck x y) (ex : Erase x x') (ey : Erase y y')
    (nx : x' ≠ []) (ny : y' ≠ []) : Stuck x' y' where
  nx := nx
  ny := ny
  sum := by rw [← ex.disp, ← ey.disp]; exact h.sum
  cross := by
    intro x₁ x₂ y₁ y₂ e1 e2 e3
    obtain ⟨A, B, f1, f2, f3⟩ := ex.split _ _ e1
    obtain ⟨C, D, g1, g2, g3⟩ := ey.split _ _ e2
    rcases h.cross A B C D f1 g1 (by rw [f2.disp, g3.disp, e3]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨f2.nil h1, g3.nil h2⟩
    · exact Or.inr ⟨f3.nil h1, g2.nil h2⟩
  left := by
    intro α β γ e hβ
    obtain ⟨A, C, f1, f2, f3⟩ := ex.split _ _ e
    obtain ⟨A, B, g1, g2, g3⟩ := f2.split _ _ rfl
    obtain ⟨h1, h2⟩ := h.left A B C (by rw [f1, g1]) (by rw [g3.disp, hβ, ex.disp])
    exact ⟨g2.nil h1, f3.nil h2⟩
  right := by
    intro α β γ e hβ
    obtain ⟨A, C, f1, f2, f3⟩ := ey.split _ _ e
    obtain ⟨A, B, g1, g2, g3⟩ := f2.split _ _ rfl
    obtain ⟨h1, h2⟩ := h.right A B C (by rw [f1, g1]) (by rw [g3.disp, hβ, ey.disp])
    exact ⟨g2.nil h1, f3.nil h2⟩

theorem stuck_false₂ {x y : Word3} (h : Stuck x y) (ax : Avoid 2 x) (ay : Avoid 2 y)
    (hP : (disp x).2 ≠ 0) : False := by
  obtain ⟨x', ex, tx⟩ := erase_tight _ x rfl
  obtain ⟨y', ey, ty⟩ := erase_tight _ y rfl
  have p1 : ∀ u v, x = u ++ v → disp u = 0 → u = [] := fun u v e hu => by
    rcases h.cross u v y [] e (by simp) (by simpa using hu) with h1 | h1
    · exact h1.1
    · exact absurd h1.2 h.ny
  have p2 : ∀ u v, x = u ++ v → disp v = 0 → v = [] := fun u v e hv => by
    have hu : disp u + disp y = 0 := by
      have := h.sum; rw [e, disp_append, hv, add_zero] at this; exact this
    rcases h.cross u v [] y e (by simp) hu with h1 | h1
    · exact absurd h1.2 h.ny
    · exact h1.1
  have q1 : ∀ u v, y = u ++ v → disp u = 0 → u = [] := fun u v e hu => by
    have hv : disp x + disp v = 0 := by
      have := h.sum; rw [e, disp_append, hu, zero_add] at this; exact this
    rcases h.cross x [] u v (by simp) e hv with h1 | h1
    · exact absurd h1.1 h.nx
    · exact h1.2
  have q2 : ∀ u v, y = u ++ v → disp v = 0 → v = [] := fun u v e hv => by
    rcases h.cross [] x u v (by simp) e (by simpa using hv) with h1 | h1
    · exact h1.2
    · exact absurd h1.1 h.nx
  have ax' := ax.of_ends (ex.head p1) (ex.last p2)
  have ay' := ay.of_ends (ey.head q1) (ey.last q2)
  have nx' : x' ≠ [] := by obtain ⟨⟨f, u, e, _⟩, _⟩ := ax'; rw [e]; simp
  have ny' : y' ≠ [] := by obtain ⟨⟨f, u, e, _⟩, _⟩ := ay'; rw [e]; simp
  exact tight_stuck_false (h.erase ex ey nx' ny') tx ty ax' ay' (by rw [← ex.disp]; exact hP)

/-! ### Renaming the letters -/

/-- The linear map of a renaming of the letters. -/
def rename (π : Fin 3 → Fin 3) : V →+ V :=
  AddMonoidHom.mk' (fun p => p.1 • vec (π 0) + p.2 • vec (π 1)) fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]; abel

theorem disp_map {π : Fin 3 → Fin 3} (h : vec (π 0) + vec (π 1) + vec (π 2) = 0) (w : Word3) :
    disp (w.map π) = rename π (disp w) := by
  have key : ∀ s, vec (π s) = rename π (vec s) := by
    intro s
    change _ = (vec s).1 • vec (π 0) + (vec s).2 • vec (π 1)
    fin_cases s
    · simp
    · simp
    · simp only [Fin.reduceFinMk, vec2, neg_one_zsmul]
      rw [← neg_add]; exact (neg_eq_of_add_eq_zero_right h).symm
  induction w with
  | nil => simp
  | cons s w ih => simp only [List.map_cons, disp_cons, map_add, ih, key]

/-- One renaming sends m to c and makes the height of P nonzero. -/
theorem good_renaming (m : Fin 3) {P : V} (hP : P ≠ 0) : ∃ π : Fin 3 → Fin 3, (∀ s, s ≠ m → π s ≠ 2) ∧
    vec (π 0) + vec (π 1) + vec (π 2) = 0 ∧ (∀ p, rename π p = 0 → p = 0) ∧ (rename π P).2 ≠ 0 := by
  have h0 : P.1 ≠ 0 ∨ P.2 ≠ 0 := by
    by_contra h; push_neg at h; exact hP (Prod.ext h.1 h.2)
  have mk : ∀ (π : Fin 3 → Fin 3) (p : V), rename π p = p.1 • vec (π 0) + p.2 • vec (π 1) :=
    fun _ _ => rfl
  have inj : ∀ (π : Fin 3 → Fin 3), (∀ x y : ℤ, x • vec (π 0) + y • vec (π 1) = 0 → x = 0 ∧ y = 0) →
      ∀ p, rename π p = 0 → p = 0 := fun π h p hp => Prod.ext (h _ _ hp).1 (h _ _ hp).2
  fin_cases m
  · by_cases h : P.1 = 0
    · refine ⟨![2, 1, 0], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega
    · refine ⟨![2, 0, 1], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega
  · by_cases h : P.2 = 0
    · refine ⟨![1, 2, 0], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega
    · refine ⟨![0, 2, 1], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega
  · by_cases h : P.2 = 0
    · refine ⟨![1, 0, 2], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega
    · refine ⟨![0, 1, 2], by decide, by decide, inj _ fun x y hxy => ?_, ?_⟩
      · simp [Prod.ext_iff] at hxy; omega
      · rw [mk]; simp; omega

theorem Avoid.map {m : Fin 3} {π : Fin 3 → Fin 3} (hπ : ∀ s, s ≠ m → π s ≠ 2) {w : Word3} (h : Avoid m w) :
    Avoid 2 (w.map π) := by
  obtain ⟨⟨f, u, e, hf⟩, v, l, e', hl⟩ := h
  exact ⟨⟨π f, u.map π, by rw [e]; rfl, hπ f hf⟩, v.map π, π l, by rw [e']; simp, hπ l hl⟩

/-- A pair without decomposition has three different letters at its ends. -/
theorem stuck_false {x y : Word3} (h : Stuck x y) (m : Fin 3) (ax : Avoid m x) (ay : Avoid m y) : False := by
  have hP : disp x ≠ 0 := by
    intro h0
    rcases h.cross x [] y [] (by simp) (by simp) (by simpa using h0) with h1 | h1
    · exact h.nx h1.1
    · exact h.ny h1.2
  obtain ⟨π, h1, h2, h3, h4⟩ := good_renaming m hP
  have hd := disp_map h2
  have zero : ∀ u v : Word3, disp (u.map π) + disp (v.map π) = 0 → disp u + disp v = 0 := fun u v e =>
    h3 _ (by rw [map_add, ← hd, ← hd]; exact e)
  have same : ∀ u v : Word3, disp (u.map π) = disp (v.map π) → disp u = disp v := fun u v e => by
    refine sub_eq_zero.mp (h3 _ ?_)
    rw [map_sub, ← hd, ← hd, e, sub_self]
  refine stuck_false₂ (x := x.map π) (y := y.map π) ⟨by simpa using h.nx, by simpa using h.ny, ?_, ?_, ?_, ?_⟩
    (ax.map h1) (ay.map h1) (by rw [hd]; exact h4)
  · rw [hd, hd, ← map_add, h.sum, map_zero]
  · intro x₁ x₂ y₁ y₂ e1 e2 e3
    obtain ⟨a, b, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e1
    obtain ⟨c, d, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e2
    rcases h.cross a b c d rfl rfl (zero _ _ e3) with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · left; simp [r1, r2]
    · right; simp [r1, r2]
  · intro α β γ e hβ
    obtain ⟨a, c, e1, e2, rfl⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a, b, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e2
    obtain ⟨r1, r2⟩ := h.left a b c e1 (same _ _ hβ)
    simp [r1, r2]
  · intro α β γ e hβ
    obtain ⟨a, c, e1, e2, rfl⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a, b, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e2
    obtain ⟨r1, r2⟩ := h.right a b c e1 (same _ _ hβ)
    simp [r1, r2]

/-! ### The decomposition -/

/-- Three different letters at the ends of the two words, in one of the four possible places. -/
def Ends (x y : Word3) : Prop :=
  ∃ p q r : Fin 3, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
    ((∃ u v, x = p :: u ++ [q] ∧ y = r :: v) ∨ (∃ u v, x = p :: u ++ [q] ∧ y = v ++ [r]) ∨
      (∃ u v, x = p :: u ∧ y = q :: v ++ [r]) ∨ ∃ u v, x = u ++ [p] ∧ y = q :: v ++ [r])

theorem two_ends {w u v : Word3} {f l : Fin 3} (h1 : w = f :: u) (h2 : w = v ++ [l]) (h : f ≠ l) :
    ∃ t, w = f :: t ++ [l] := by
  cases v with
  | nil =>
    rw [h1] at h2
    exact absurd (List.cons.inj h2).1 h
  | cons f' v =>
    rw [h1, List.cons_append] at h2
    obtain ⟨rfl, h3⟩ := List.cons.inj h2
    exact ⟨v, by rw [h1, h3]; rfl⟩

/-- Every pair of nonempty words whose concatenation is in MIX can be decomposed. -/
theorem decompose {x y : Word3} (nx : x ≠ []) (ny : y ≠ []) (hs : disp x + disp y = 0) :
    (∃ x₁ x₂ y₁ y₂, x = x₁ ++ x₂ ∧ y = y₁ ++ y₂ ∧ disp x₁ + disp y₂ = 0 ∧
      ¬ (x₁ = [] ∧ y₂ = []) ∧ ¬ (x₂ = [] ∧ y₁ = [])) ∨
    (∃ α β γ, x = α ++ β ++ γ ∧ β ≠ [] ∧ disp β = disp x ∧ ¬ (α = [] ∧ γ = [])) ∨
    (∃ α β γ, y = α ++ β ++ γ ∧ β ≠ [] ∧ disp β = disp y ∧ ¬ (α = [] ∧ γ = [])) ∨ Ends x y := by
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have cr : ∀ x₁ x₂ y₁ y₂, x = x₁ ++ x₂ → y = y₁ ++ y₂ → disp x₁ + disp y₂ = 0 →
      (x₁ = [] ∧ y₂ = []) ∨ (x₂ = [] ∧ y₁ = []) := fun x₁ x₂ y₁ y₂ e1 e2 e3 => by
    by_contra h
    push_neg at h
    exact absurd (c1 x₁ x₂ y₁ y₂ e1 e2 e3 (fun a b => h.1 a b)) (by simpa using h.2)
  have hx : disp x ≠ 0 := fun h0 => by
    rcases cr x [] y [] (by simp) (by simp) (by simpa using h0) with h1 | h1
    · exact nx h1.1
    · exact ny h1.2
  have hy : disp y ≠ 0 := fun h0 => hx (by rw [h0, add_zero] at hs; exact hs)
  have hst : Stuck x y := ⟨nx, ny, hs, cr,
    fun α β γ e1 e2 => c2 α β γ e1 (by rintro rfl; exact hx e2.symm) e2,
    fun α β γ e1 e2 => c3 α β γ e1 (by rintro rfl; exact hy e2.symm) e2⟩
  obtain ⟨f, u, e1⟩ := List.exists_cons_of_ne_nil nx
  obtain ⟨s, v, e2⟩ := List.exists_cons_of_ne_nil ny
  obtain ⟨u', l, e3⟩ : ∃ u' l, x = u' ++ [l] := by
    rcases List.eq_nil_or_concat x with h | ⟨u', l, h⟩
    · exact absurd h nx
    · exact ⟨u', l, by rw [h]; simp⟩
  obtain ⟨v', t, e4⟩ : ∃ v' t, y = v' ++ [t] := by
    rcases List.eq_nil_or_concat y with h | ⟨v', t, h⟩
    · exact absurd h ny
    · exact ⟨v', t, by rw [h]; simp⟩
  have three : ∀ p q r : Fin 3, ¬ (p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      ((p = f ∧ q = l ∧ r = s) ∨ (p = f ∧ q = l ∧ r = t) ∨ (p = f ∧ q = s ∧ r = t) ∨
        (p = l ∧ q = s ∧ r = t))) := by
    rintro p q r ⟨h1, h2, h3, h | h | h | h⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · obtain ⟨w, hw⟩ := two_ends e1 e3 h1
      exact c4 ⟨_, _, _, h1, h2, h3, Or.inl ⟨w, v, hw, e2⟩⟩
    · obtain ⟨w, hw⟩ := two_ends e1 e3 h1
      exact c4 ⟨_, _, _, h1, h2, h3, Or.inr (Or.inl ⟨w, v', hw, e4⟩)⟩
    · obtain ⟨w, hw⟩ := two_ends e2 e4 h2
      exact c4 ⟨_, _, _, h1, h2, h3, Or.inr (Or.inr (Or.inl ⟨u, w, e1, hw⟩))⟩
    · obtain ⟨w, hw⟩ := two_ends e2 e4 h2
      exact c4 ⟨_, _, _, h1, h2, h3, Or.inr (Or.inr (Or.inr ⟨u', w, e3, hw⟩))⟩
  have avoid : ∃ m, f ≠ m ∧ l ≠ m ∧ s ≠ m ∧ t ≠ m := by
    revert three
    clear * -
    revert f l s t
    decide
  obtain ⟨m, m1, m2, m3, m4⟩ := avoid
  exact stuck_false hst m ⟨⟨f, u, e1, m1⟩, u', l, e3, m2⟩ ⟨⟨s, v, e2, m3⟩, v', t, e4, m4⟩

end P13.Mix
