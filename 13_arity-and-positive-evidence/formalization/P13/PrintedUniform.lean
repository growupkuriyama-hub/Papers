import P13.PrintedGrowth

/-! The bounds on the witness set that hold for every typing and every number of holes, in final form.

`witness_exponential`: the remark after Proposition 3.8. The printed bound is
2^{O_s(|G|)}·poly(|G|, τ_rule); the bound proved here is 2^{O_s(|G|)}, for every fan-out and every rank.
`witness_linear`: the remark at the end of Section 7.5 on grammars of rank one. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General
open P13.TupleContext hiding fill

/-! ### Functions bounded by 2^{Cz} -/

def ExpB (F : ℕ → ℕ) : Prop := ∃ C, ∀ z, 1 ≤ z → F z ≤ 2^(C*z)

theorem ExpB.const (a : ℕ) : ExpB fun _ => a :=
  ⟨a, fun z hz => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right a hz))⟩

theorem ExpB.id : ExpB fun z => z := ⟨1, fun z _ => by simpa using (Nat.lt_two_pow_self (n := z)).le⟩

theorem ExpB.mul {F H : ℕ → ℕ} (h : ExpB F) (h' : ExpB H) : ExpB fun z => F z * H z := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  exact ⟨C+D, fun z hz => (Nat.mul_le_mul (h z hz) (h' z hz)).trans (by rw [← pow_add, Nat.add_mul])⟩

theorem ExpB.add {F H : ℕ → ℕ} (h : ExpB F) (h' : ExpB H) : ExpB fun z => F z + H z := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  refine ⟨C+D+1, fun z hz => ?_⟩
  have h1 : 2^(C*z) ≤ 2^((C+D)*z) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have h2 : 2^(D*z) ≤ 2^((C+D)*z) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have h3 : 2^((C+D)*z+1) ≤ 2^((C+D+1)*z) :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul (C+D) 1 z]; omega)
  rw [pow_succ] at h3
  have := h z hz
  have := h' z hz
  change F z + H z ≤ _
  omega

theorem ExpB.power (a : ℕ) : ExpB fun z => a^z :=
  ⟨a, fun z _ => (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)).le z).trans (by rw [← pow_mul])⟩

section Main
variable {A S N : Type*} [Semigroup S] [Fintype S] [Fintype N] {G : Grammar A N} {s : PosWord A →ₙ* S}

/-- The number of symbols of one nonterminal. -/
abbrev symC (S : Type*) [Fintype S] (f : ℕ) : ℕ := 2^(f-1) * (Fintype.card S + 1)^f

/-- One rule for each symbol has total weight at most a constant times |G|. -/
theorem weight_sum {f : ℕ} (hF : ∀ X, G.fan X ≤ f) {P : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) (hV : (VM G s).Finite) {R : Symb N S → Rule A (Symb N S)}
    (hR : ∀ σ ∈ VM G s, (σ, R σ) ∈ PM G s) :
    ∑ τ ∈ hV.toFinset, wt (R τ) ≤ symC S f * size P ∧ hV.toFinset.card ≤ symC S f * size P := by
  classical
  let K : N → ℕ := fun X => ∑ x ∈ P.filter fun x => x.1 = X, (1 + x.2.rank + x.2.body.flatten.length)
  have h1 : ∀ τ ∈ hV.toFinset, wt (R τ) ≤ K τ.1 := by
    intro τ hτ
    obtain ⟨r, hr, h2, h3⟩ := rule_source (hR τ (hV.mem_toFinset.mp hτ))
    have h4 := Finset.single_le_sum (f := fun x : N × Rule A N => 1 + x.2.rank + x.2.body.flatten.length)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨(hP _).mp hr, rfl⟩ :
        (τ.1, r) ∈ P.filter fun x => x.1 = τ.1)
    have h5 := letters_le_length r.body.flatten
    refine le_trans ?_ h4
    unfold wt; simp only; omega
  have hcount : ∀ X : N, (hV.toFinset.filter fun σ => σ.1 = X).card ≤ symC S f := by
    intro X
    have := (symbol_count (s := s) hF X).2
    rw [← Set.ncard_coe_Finset]
    refine le_trans (le_of_eq ?_) this
    congr 1; ext σ; simp
  have hfib : ∀ F : N → ℕ, ∑ τ ∈ hV.toFinset, F τ.1 ≤ symC S f * ∑ X : N, F X := by
    intro F
    rw [← Finset.sum_fiberwise hV.toFinset (fun τ => τ.1), mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [Finset.sum_congr rfl fun τ hτ => by rw [(mem_filter.mp hτ).2], sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hcount X)
  constructor
  · refine (Finset.sum_le_sum h1).trans ((hfib K).trans (Nat.mul_le_mul_left _ ?_))
    have : ∑ X : N, K X = ∑ x ∈ P, (1 + x.2.rank + x.2.body.flatten.length) :=
      Finset.sum_fiberwise P (fun x => x.1) _
    rw [this]; exact Nat.le_add_left _ _
  · have := hfib fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_univ] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem total_around {vs u : Tup A} (h : vs.length = u.length + 1) :
    total (trace vs u).1 = total vs := by
  have h1 := congrArg List.length (fill_trace h)
  rw [length_fill (trace_wf vs u).len, length_fill h, total_trace h] at h1
  omega

variable [LinearOrder A] [Finite A] {f h : ℕ}

omit [Fintype S] [Fintype N] in
/-- Bounds on the yields and on the words around the symbols bound ω_≡ and χ_≡. -/
theorem representative_bounds (hT : Target G s f h) {M C : ℕ}
    (hM : ∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ M)
    (hC : ∀ σ ∈ VM G s, ∃ vs, Ctx G σ.1 vs ∧ gaps vs (G.fan σ.1) = σ.2.2 ∧ total vs ≤ C) :
    ∀ σ ∈ VM G s, total (omega G s σ) ≤ M ∧ total (chi G s σ) ≤ C := by
  intro σ hσ
  obtain ⟨x, h1, h2⟩ := hM σ hσ
  obtain ⟨vs, h3, h4, h5⟩ := hC σ hσ
  refine ⟨(omega_le hσ h1).trans h2, ?_⟩
  obtain ⟨u, h6, h7, h8⟩ := der_of_yield h1
  have hl : vs.length = u.length + 1 := by rw [h3.length, h6.length]
  have h9 : x = (trace vs u).2 := by rw [h8, trace_tr hl, h6.length, h4]
  have hw := trace_wf vs u
  refine ((chi_spec hT hσ).total_le ?_).trans ((total_around hl).le.trans h5)
  rw [(omega_equiv hT hσ h1).2, h9]
  exact ⟨⟨hw.len, hw.inner⟩, by rw [fill_trace hl]; exact h3.accepts h6⟩

omit [Semigroup S] [Fintype S] [LinearOrder A] [Finite A] in
theorem rule_size {P : Finset (N × Rule A N)} (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) {X : N}
    {r : Rule A N} (hr : (X, r) ∈ G.rules) : letters r.body.flatten + r.rank ≤ size P := by
  have h1 := Finset.single_le_sum (f := fun x : N × Rule A N => 1 + x.2.rank + x.2.body.flatten.length)
    (fun _ _ => Nat.zero_le _) ((hP _).mp hr)
  have h2 := letters_le_length r.body.flatten
  unfold size; simp only at h1; omega

omit [LinearOrder A] [Finite A] in
theorem cost_set {W : Set (List A)} (hW : W.Finite) {c l : ℕ} (h1 : W.ncard ≤ c)
    (h2 : ∀ w ∈ W, w.length ≤ l) : ∑ w ∈ hW.toFinset, (w.length + 1) ≤ c * (l + 1) := by
  refine (Finset.sum_le_card_nsmul _ _ (l+1) fun w hw =>
    Nat.succ_le_succ (h2 w (hW.mem_toFinset.mp hw))).trans ?_
  rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hW]
  exact Nat.mul_le_mul_right _ h1

omit [LinearOrder A] [Finite A] in
theorem size_pos (P : Finset (N × Rule A N)) (G : Grammar A N) : 1 ≤ size P := by
  have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
  unfold size; omega

end Main

/-- For every typing s, every fan-out bound f and every number h ≥ f of holes the witness set has cost
at most 2^{C|G|}, for a constant C depending on s and f only. No condition TC(s) is assumed. -/
theorem witness_exponential {S : Type*} [Semigroup S] [Fintype S] (f : ℕ) :
    ∃ C : ℕ, ∀ {A : Type*} [LinearOrder A] [Finite A] {N : Type*} [Fintype N] (s : PosWord A →ₙ* S)
      (h : ℕ) (G : Grammar A N) (P : Finset (N × Rule A N)), (∀ x, x ∈ G.rules ↔ x ∈ P) →
      Target G s f h → ∃ hW : (Wit G s).Finite,
        ∑ w ∈ hW.toFinset, (w.length + 1) ≤ 2^(C * size P) := by
  let c := symC S f
  let M : ℕ → ℕ := fun z => 2^(c*z)
  let ℓ : ℕ → ℕ := fun z => M z + c*z*(z + z*M z)
  have eM : ExpB M := ⟨c, fun z _ => le_rfl⟩
  have eℓ : ExpB ℓ := .add eM (.mul (.mul (.const c) .id) (.add .id (.mul .id eM)))
  have key : ExpB fun z => (c + 2^(f-1) * ((Fintype.card S + 1)^f)^z + 1) * z *
      ((z + (2 + z) * ℓ z) + 1) :=
    .mul (.mul (.add (.add (.const c) (.mul (.const _) (.power _))) (.const 1)) .id)
      (.add (.add .id (.mul (.add (.const 2) .id) eℓ)) (.const 1))
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun {A} _ _ {N} _ s h G P hP hT => ?_⟩
  have hW := wit_finite hT hP
  refine ⟨hW, ?_⟩
  have hz : 1 ≤ size P := size_pos P G
  have hV := symbols_finite (G := G) (s := s)
  obtain ⟨R, hR, h1, _⟩ := short_yields hV
  obtain ⟨w1, w2⟩ := weight_sum hT.fan hP hV hR
  have hM : ∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ M (size P) := by
    intro σ hσ
    obtain ⟨x, h2, h3⟩ := h1 σ hσ
    refine ⟨x, h2, h3.trans ?_⟩
    calc ∏ τ ∈ hV.toFinset, wt (R τ) ≤ ∏ τ ∈ hV.toFinset, 2^(wt (R τ)) :=
          Finset.prod_le_prod' fun τ _ => Nat.lt_two_pow_self.le
      _ = 2^(∑ τ ∈ hV.toFinset, wt (R τ)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) w1
  have hctx := short_around_symbols hV hM (T := size P + size P * M (size P)) (by
    intro X r hr
    have := rule_size hP hr
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega)))
  have hb := representative_bounds hT hM (C := c * size P * (size P + size P * M (size P)))
    fun σ hσ => by
      obtain ⟨vs, a, b, d⟩ := hctx σ hσ
      exact ⟨vs, a, b, d.trans (Nat.mul_le_mul_right _ w2)⟩
  have hlen := wit_length_letters hT (t := size P) (r := size P) (ℓ := ℓ (size P))
    (fun X ρ hρ => by have := rule_size hP hρ; omega) (fun X ρ hρ => by have := rule_size hP hρ; omega)
    fun σ hσ => ⟨(hb σ hσ).1.trans (Nat.le_add_right _ _), (hb σ hσ).2.trans (Nat.le_add_left _ _)⟩
  have hcard := wit_count (s := s) hT.fan hP (c := size P)
    fun X ρ hρ => by have := rule_size hP hρ; omega
  refine (cost_set hW hcard (l := size P + (2 + size P) * ℓ (size P)) fun w hw => ?_).trans (hC _ hz)
  refine (hlen w hw).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  omega

/-- For grammars of rank one, in particular linear grammars, the witness set has cost at most
C|G|³, for every typing and every number of holes. -/
theorem witness_linear {S : Type*} [Semigroup S] [Fintype S] (f : ℕ) :
    ∃ C : ℕ, ∀ {A : Type*} [LinearOrder A] [Finite A] {N : Type*} [Fintype N] (s : PosWord A →ₙ* S)
      (h : ℕ) (G : Grammar A N) (P : Finset (N × Rule A N)), (∀ x, x ∈ G.rules ↔ x ∈ P) →
      Target G s f h → (∀ X r, (X, r) ∈ G.rules → r.rank ≤ 1) → ∃ hW : (Wit G s).Finite,
        ∑ w ∈ hW.toFinset, (w.length + 1) ≤ C * (size P)^3 := by
  let c := symC S f
  let c₁ := c + 2^(f-1) * ((Fintype.card S + 1)^f)^1 + 1
  refine ⟨c₁ * (2 + 2*c), fun {A} _ _ {N} _ s h G P hP hT hr => ?_⟩
  have hW := wit_finite hT hP
  refine ⟨hW, ?_⟩
  have hz : 1 ≤ size P := size_pos P G
  have hV := symbols_finite (G := G) (s := s)
  obtain ⟨R, hR, _, h1⟩ := short_yields hV
  obtain ⟨w1, w2⟩ := weight_sum hT.fan hP hV hR
  have hM : ∀ σ ∈ VM G s, ∃ x, Yield (PM G s) σ x ∧ total x ≤ c * size P := by
    intro σ hσ
    obtain ⟨x, h2, h3⟩ := h1 hr σ hσ
    exact ⟨x, h2, h3.trans w1⟩
  have hctx := short_around_symbols hV hM (T := size P) (by
    intro X r h
    have := rule_size hP h
    have h0 : r.rank - 1 = 0 := by have := hr X r h; omega
    rw [h0, Nat.zero_mul]; omega)
  have hb := representative_bounds hT hM (C := c * size P * size P) fun σ hσ => by
      obtain ⟨vs, a, b, d⟩ := hctx σ hσ
      exact ⟨vs, a, b, d.trans (Nat.mul_le_mul_right _ w2)⟩
  have hle : c * size P ≤ c * size P * size P := Nat.le_mul_of_pos_right _ hz
  have hlen := wit_length_letters hT (t := size P) (r := 1) (ℓ := c * size P * size P)
    (fun X ρ hρ => by have := rule_size hP hρ; omega) hr
    fun σ hσ => ⟨(hb σ hσ).1.trans hle, (hb σ hσ).2⟩
  refine (cost_set hW (wit_count (s := s) hT.fan hP hr) hlen).trans ?_
  have h2 : size P + (1 + max 1 1) * (c * size P * size P) + 1 ≤ (2 + 2*c) * (size P * size P) := by
    have h3 : size P ≤ size P * size P := Nat.le_mul_self _
    have e : (2 + 2*c) * (size P * size P) = 2 * (size P * size P) + 2 * (c * size P * size P) := by ring
    rw [e]; simp only [Nat.max_self]; omega
  refine (Nat.mul_le_mul_left _ h2).trans (le_of_eq ?_)
  simp only [c₁, c]; ring

end P13.Printed
