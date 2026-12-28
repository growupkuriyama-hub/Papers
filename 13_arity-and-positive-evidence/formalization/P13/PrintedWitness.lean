import P13.PrintedRefinement
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice

/-! Section 3.2 as printed since 28 December 2026: the representative ω_≡(A^{t,J}) is the
shortest element of the class [A^{t,J}], and χ_≡(A^{t,J}) is the shortest context that accepts it, in both
cases the first in the lexicographic order among those of equal length. The witness set is the set
(1), Proposition 3.5 is proved for this set and for the printed grammars, and Corollary 3.6
bounds the representatives and the contexts. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General P13.Observation
open P13.TupleContext hiding fill

/-! ### The first of the shortest elements -/

section First
variable {A : Type*} [LinearOrder A]

/-- x is a shortest element of C, and the first one among those in lexicographic order. -/
def IsFirst (C : Set (Tup A)) (x : Tup A) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, total x < total y ∨ (total x = total y ∧ x ≤ y)

theorem IsFirst.unique {C : Set (Tup A)} {x y : Tup A} (hx : IsFirst C x) (hy : IsFirst C y) :
    x = y := by
  rcases hx.2 y hy.1 with h | ⟨h, h'⟩ <;> rcases hy.2 x hx.1 with k | ⟨k, k'⟩
  · omega
  · omega
  · omega
  · exact le_antisymm h' k'

omit [LinearOrder A] in
theorem finite_tuples [Finite A] (n m : ℕ) : {x : Tup A | x.length = n ∧ total x ≤ m}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton ([] : Tup A)).subset fun x hx => ?_
    exact List.length_eq_zero_iff.mp hx.1
  | succ n ih =>
    refine (Set.Finite.image2 (fun (a : List A) (x : Tup A) => a :: x)
      (List.finite_length_le A m) ih).subset ?_
    rintro x ⟨h1, h2⟩
    cases x with
    | nil => simp at h1
    | cons a x =>
      have e : total (a :: x) = a.length + total x := by simp [total]
      exact ⟨a, by simp only [Set.mem_setOf_eq]; omega, x,
        ⟨by simpa using h1, by omega⟩, rfl⟩

theorem exists_first [Finite A] {C : Set (Tup A)} {n : ℕ} (hn : ∀ x ∈ C, x.length = n)
    (h : C.Nonempty) : ∃ x, IsFirst C x := by
  classical
  let m := sInf (total '' C)
  obtain ⟨x₀, h0, h1⟩ : ∃ x ∈ C, total x = m := Nat.sInf_mem (h.image total)
  have hmin : ∀ y ∈ C, m ≤ total y := fun y hy => Nat.sInf_le ⟨y, hy, rfl⟩
  have hfin : {x | x ∈ C ∧ total x = m}.Finite :=
    (finite_tuples n m).subset fun x hx => ⟨hn x hx.1, hx.2.le⟩
  obtain ⟨x, hx, h2⟩ := hfin.toFinset.exists_min_image id ⟨x₀, by simp [h0, h1]⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, id] at hx h2
  refine ⟨x, hx.1, fun y hy => ?_⟩
  rcases (hmin y hy).lt_or_eq with h3 | h3
  · left; omega
  · right; exact ⟨by omega, h2 y ⟨hy, h3.symm⟩⟩

open Classical in
/-- The first element. -/
noncomputable def first (C : Set (Tup A)) : Tup A := if h : ∃ x, IsFirst C x then h.choose else []

theorem first_spec [Finite A] {C : Set (Tup A)} {n : ℕ} (hn : ∀ x ∈ C, x.length = n)
    (h : C.Nonempty) : IsFirst C (first C) := by
  have := exists_first hn h
  rw [first, dif_pos this]
  exact this.choose_spec

theorem IsFirst.total_le {C : Set (Tup A)} {x y : Tup A} (h : IsFirst C x) (hy : y ∈ C) :
    total x ≤ total y := by
  rcases h.2 y hy with h | h
  · exact h.le
  · exact h.1.le

end First

/-! ### Representatives, contexts and the witness set -/

variable {A S N : Type*} [LinearOrder A] [Semigroup S]

/-- [A^{t,J}]: the class of the yields of the symbol. -/
def cls (G : Grammar A N) (s : PosWord A →ₙ* S) (σ : Symb N S) : Set (Tup A) :=
  {x | ∃ y, Yield (PM G s) σ y ∧ Equiv s (lang G) x y}

/-- ω_≡(A^{t,J}). -/
noncomputable def omega (G : Grammar A N) (s : PosWord A →ₙ* S) (σ : Symb N S) : Tup A :=
  first (cls G s σ)

/-- χ_≡(A^{t,J}). -/
noncomputable def chi (G : Grammar A N) (s : PosWord A →ₙ* S) (σ : Symb N S) : Tup A :=
  first (dist (lang G) (omega G s σ))

/-- ω_≡(π) = ρ[ω_≡(B₁),…,ω_≡(B_k)]. -/
noncomputable def omegaRule (G : Grammar A N) (s : PosWord A →ₙ* S) (ρ : Rule A (Symb N S)) :
    Tup A := ρ.eval fun n => omega G s (ρ.child n)

/-- The witness set (1). -/
def Wit (G : Grammar A N) (s : PosWord A →ₙ* S) : Set (List A) :=
  {w | ∃ σ ∈ VM G s, w = fill (chi G s σ) (omega G s σ)} ∪
    {w | ∃ π ∈ PM G s, w = fill (chi G s π.1) (omegaRule G s π.2)} ∪ (lang G ∩ {[]})

/-- A presentation of a target: fan-out at most f, and the substitutability conditions up to h ≥ f. -/
structure Target (G : Grammar A N) (s : PosWord A →ₙ* S) (f h : ℕ) : Prop where
  fan : ∀ X, G.fan X ≤ f
  le : f ≤ h
  sub : lang G ∈ Promise s h

variable [Finite A] {G : Grammar A N} {s : PosWord A →ₙ* S} {f h : ℕ}

theorem omega_spec {σ : Symb N S} (hσ : σ ∈ VM G s) : IsFirst (cls G s σ) (omega G s σ) := by
  obtain ⟨x₀, h0⟩ := yield_exists hσ
  obtain ⟨t, E, hE⟩ := symbol_context hσ
  refine first_spec (n := t.length) ?_ ⟨x₀, x₀, h0, Equiv.refl _⟩
  rintro x ⟨y, h1, h2⟩
  rw [typ_len h2.1, ← (hE y h1).2.2.1]; simp [ty, typ]

/-- The representative is equivalent to every yield of its symbol. -/
theorem omega_equiv (hT : Target G s f h) {σ : Symb N S} (hσ : σ ∈ VM G s) {x : Tup A}
    (hx : Yield (PM G s) σ x) : Equiv s (lang G) (omega G s σ) x := by
  obtain ⟨y, h1, h2⟩ := (omega_spec hσ).1
  exact h2.trans (symbol_class hT.fan hT.le hT.sub hσ h1 hx)

/-- The representative is a tuple of nonempty words of arity 1,…,f. -/
theorem omega_pos (hT : Target G s f h) {σ : Symb N S} (hσ : σ ∈ VM G s) :
    Pos (omega G s σ) ∧ 1 ≤ (omega G s σ).length ∧ (omega G s σ).length ≤ f := by
  obtain ⟨x, hx⟩ := yield_exists hσ
  obtain ⟨t, E, hE⟩ := symbol_context hσ
  obtain ⟨p1, p2, _, p4, _, _⟩ := hE x hx
  have he := omega_equiv hT hσ hx
  have hl := typ_len he.1
  exact ⟨ne_of_typ he.1.symm p1, by rw [hl]; exact List.length_pos_iff.mpr p2,
    by rw [hl]; exact p4.trans (hT.fan _)⟩

/-- The representative is no longer than any yield of the symbol. -/
theorem omega_le {σ : Symb N S} (hσ : σ ∈ VM G s) {x : Tup A} (hx : Yield (PM G s) σ x) :
    total (omega G s σ) ≤ total x := (omega_spec hσ).total_le ⟨x, hx, Equiv.refl _⟩

theorem chi_spec (hT : Target G s f h) {σ : Symb N S} (hσ : σ ∈ VM G s) :
    IsFirst (dist (lang G) (omega G s σ)) (chi G s σ) := by
  refine first_spec (n := (omega G s σ).length + 1) (fun E hE => hE.1.1) ?_
  obtain ⟨x, hx⟩ := yield_exists hσ
  obtain ⟨t, E, hE⟩ := symbol_context hσ
  obtain ⟨_, _, _, _, p5, p6⟩ := hE x hx
  rw [(omega_equiv hT hσ hx).2]
  exact ⟨E, p5, p6⟩

omit [Finite A] in
/-- χ_≡ depends only on the class: two symbols with the same class have the same context. -/
theorem chi_class {σ σ' : Symb N S} (h : cls G s σ = cls G s σ') : chi G s σ = chi G s σ' := by
  unfold chi omega; rw [h]

omit [LinearOrder A] [Finite A] in
theorem total_hole : total ([[], []] : Tup A) = 0 := rfl

/-- The context of a start symbol is the hole. -/
theorem chi_start (hT : Target G s f h) {σ : Symb N S} (hσ : σ ∈ VM G s) (h0 : σ.1 = G.start) :
    chi G s σ = [[], []] ∧ ∃ w ∈ lang G, w ≠ [] ∧ omega G s σ = [w] := by
  obtain ⟨x, hx⟩ := yield_exists hσ
  obtain ⟨u, h1, _, h3⟩ := der_of_yield hx
  have hl := h1.length
  rw [h0, G.start_fan] at hl
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨t, E, hE⟩ := symbol_context hσ
  have hxne := (hE x hx).2.1
  have hv : v ≠ [] := by
    rintro rfl; exact hxne (by rw [h3]; simp [tr, segs])
  rw [tr_word hv] at h3
  subst h3
  have hvL : v ∈ lang G := by rw [h0] at h1; exact h1
  have he := omega_equiv hT hσ hx
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp (typ_len he.1)
  have hwL : w ∈ lang G := by
    rw [hw] at he
    simpa using ((word_equiv.mp he).2 [] []).mpr (by simpa using hvL)
  have hmem : ([[], []] : Tup A) ∈ dist (lang G) (omega G s σ) := by
    rw [hw]; exact ⟨isContext_one _ _, by simpa [fill] using hwL⟩
  have hs := chi_spec hT hσ
  have ht := hs.total_le hmem
  rw [total_hole] at ht
  have hc := hs.1.1.1
  rw [hw] at hc
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hc
  rw [hab] at ht
  have ht' : a.length + (b.length + 0) = 0 := by simpa [total] using ht
  have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
  have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨by rw [hab, ha, hb], w, hwL, ?_, hw⟩
  exact (omega_pos hT hσ).1 w (by rw [hw]; simp)

/-! ### Proposition 3.5 -/

omit [LinearOrder A] [Finite A] in
theorem rule_tpl {σ : Symb N S} {ρ : Rule A (Symb N S)} (hπ : (σ, ρ) ∈ PM G s) {zs : ℕ → Tup A}
    (hz : ∀ n < ρ.rank, Yield (PM G s) (ρ.child n) (zs n)) :
    Tpl ρ.rank (fun n => (zs n).length) ρ.body := by
  obtain ⟨X, r, vs, ys, hr, hv, kids, hne, he⟩ := id hπ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine refine_tpl hr hv.length kids fun n hn => ?_
  obtain ⟨h1, h2⟩ := kept_lt hn
  have hc := (rule_symbols hπ).2 n hn
  obtain ⟨t, E, hE⟩ := symbol_context hc
  have hy : Yield (PM G s) ((refRule s X r vs ys).child n) (kidTr r vs ys (kept r ys)[n]) := by
    rw [refine_child hn, kidTr_tr hr kids h1]
    exact yield_of_der (kids _ h1) _ (.step hv hr h1 ys fun j hj _ => kids j hj) h2
  have e1 := (hE _ (hz n hn)).2.2.1
  have e2 := (hE _ hy).2.2.1
  exact typ_len (e1.trans e2.symm)

theorem rule_tpl_omega (hT : Target G s f h) {σ : Symb N S} {ρ : Rule A (Symb N S)}
    (hπ : (σ, ρ) ∈ PM G s) : Tpl ρ.rank (fun n => (omega G s (ρ.child n)).length) ρ.body := by
  choose! zs hz using fun n (hn : n < ρ.rank) => yield_exists ((rule_symbols hπ).2 n hn)
  have h1 := rule_tpl hπ hz
  refine ⟨h1.bnd, fun i hi => ?_, h1.rows⟩
  rw [h1.ord i hi, typ_len (omega_equiv hT ((rule_symbols hπ).2 i hi) (hz i hi)).1]

/-- ω_≡(π) belongs to the class of the head. -/
theorem omegaRule_equiv (hT : Target G s f h) {σ : Symb N S} {ρ : Rule A (Symb N S)}
    (hπ : (σ, ρ) ∈ PM G s) : Equiv s (lang G) (omega G s σ) (omegaRule G s ρ) := by
  obtain ⟨h1, h2⟩ := rule_symbols hπ
  choose! zs hz using fun n (hn : n < ρ.rank) => yield_exists (h2 n hn)
  have hy : Yield (PM G s) σ (ρ.eval zs) := .node hπ zs hz
  refine (omega_equiv hT h1 hy).trans (Equiv.symm ?_)
  refine good_template_equiv (rule_tpl_omega hT hπ) (fun n hn => (omega_pos hT (h2 n hn)).1)
    (fun n hn => ?_) fun n hn => omega_equiv hT (h2 n hn) (hz n hn)
  obtain ⟨t, E, hE⟩ := symbol_context (h2 n hn)
  exact (hE _ (hz n hn)).1

theorem chi_accepts_rule (hT : Target G s f h) {σ : Symb N S} {ρ : Rule A (Symb N S)}
    (hπ : (σ, ρ) ∈ PM G s) : chi G s σ ∈ dist (lang G) (omegaRule G s ρ) := by
  rw [← (omegaRule_equiv hT hπ).2]
  exact (chi_spec hT (rule_symbols hπ).1).1

theorem wit_subset (hT : Target G s f h) : Wit G s ⊆ lang G := by
  rintro w ((⟨σ, hσ, rfl⟩ | ⟨π, hπ, rfl⟩) | hw)
  · exact (chi_spec hT hσ).1.2
  · exact (chi_accepts_rule hT (σ := π.1) (ρ := π.2) hπ).2
  · exact hw.1

/-- The length bound, with any bound t on the number of letters in a rule: if the representatives and the contexts have length
at most ℓ, then every word has length at most t + (1+max(1,r_G))ℓ. -/
theorem wit_length_letters (hT : Target G s f h) {t r ℓ : ℕ}
    (ht : ∀ X ρ, (X, ρ) ∈ G.rules → letters ρ.body.flatten ≤ t)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r)
    (hℓ : ∀ σ ∈ VM G s, total (omega G s σ) ≤ ℓ ∧ total (chi G s σ) ≤ ℓ) :
    ∀ w ∈ Wit G s, w.length ≤ t + (1 + max 1 r) * ℓ := by
  have e : (1 + max 1 r) * ℓ = ℓ + max 1 r * ℓ := by ring
  have e1 : ℓ ≤ max 1 r * ℓ := Nat.le_mul_of_pos_left _ (by omega)
  have e2 : r * ℓ ≤ max 1 r * ℓ := Nat.mul_le_mul_right _ (le_max_right _ _)
  rintro w ((⟨σ, hσ, rfl⟩ | ⟨⟨σ, ρ⟩, hπ, rfl⟩) | hw)
  · obtain ⟨h1, h2⟩ := hℓ σ hσ
    rw [length_fill (chi_spec hT hσ).1.1.1]; omega
  · obtain ⟨h1, h2⟩ := rule_symbols hπ
    have h3 := (hℓ σ h1).2
    have hTp := rule_tpl_omega hT hπ
    have h4 : total (omegaRule G s ρ) ≤ t + r * ℓ := by
      rw [omegaRule, Rule.eval, total_rows, sum_by_child _ ρ.rank _ hTp.bnd]
      obtain ⟨_, X, r', hr', h5, h6⟩ := refined_rules hπ
      refine Nat.add_le_add (h6.le.trans (ht _ _ hr')) ?_
      calc _ ≤ ∑ _i ∈ range ρ.rank, ℓ := Finset.sum_le_sum fun i hi => by
            have hi := mem_range.mp hi
            rw [hTp.ord i hi, List.map_map]
            exact le_trans (le_of_eq (total_eq_sum (omega G s (ρ.child i)))) (hℓ _ (h2 i hi)).1
        _ = ρ.rank * ℓ := by simp
        _ ≤ r * ℓ := Nat.mul_le_mul_right _ (h5.trans (hr _ _ hr'))
    change (fill (chi G s σ) (omegaRule G s ρ)).length ≤ _
    rw [length_fill (chi_accepts_rule hT hπ).1.1]; omega
  · have : w = [] := hw.2
    rw [this]; exact Nat.zero_le _

/-- The length bound of Proposition 3.5: if the representatives and the contexts have length
at most ℓ, then every word has length at most τ_rule + (1+max(1,r_G))ℓ. -/
theorem wit_length (hT : Target G s f h) {t r ℓ : ℕ} (ht : ThickLE G t)
    (hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ r)
    (hℓ : ∀ σ ∈ VM G s, total (omega G s σ) ≤ ℓ ∧ total (chi G s σ) ≤ ℓ) :
    ∀ w ∈ Wit G s, w.length ≤ t + (1 + max 1 r) * ℓ :=
  wit_length_letters hT (fun _ _ hρ => (ruleMu_le ht hρ).1.trans (ruleMu_le ht hρ).2) hr hℓ

theorem omega_name (hT : Target G s f h) {K : Set (List A)} (hK : Wit G s ⊆ K) {σ : Symb N S}
    (hσ : σ ∈ VM G s) : ∃ hx, name K f (omega G s σ) = some ⟨omega G s σ, hx⟩ := by
  obtain ⟨h1, h2, h3⟩ := omega_pos hT hσ
  have hx : (1 ≤ (omega G s σ).length ∧ (omega G s σ).length ≤ f) ∧ Observed K (omega G s σ) :=
    ⟨⟨h2, h3⟩, h1, chi G s σ, (chi_spec hT hσ).1.1, hK (.inl (.inl ⟨σ, hσ, rfl⟩))⟩
  exact ⟨hx, by simp only [name]; rw [dif_pos]⟩

/-- Every yield of A^{t,J} in G^M is a yield of ⟦ω_≡(A^{t,J})⟧ in the reconstructed grammar. -/
theorem yields_reconstructed (hT : Target G s f h) {K : Set (List A)} (hK : Wit G s ⊆ K)
    {cap : ℕ → Prop} (hcap : ∀ X ρ, (X, ρ) ∈ G.rules → ∀ k ≤ ρ.rank, cap k) {σ : Symb N S}
    {x : Tup A} (hx : Yield (PM G s) σ x) : Der (MRec s K f cap) (name K f (omega G s σ)) x := by
  induction hx with
  | @node σ ρ hπ zs hz ih =>
    obtain ⟨h1, h2⟩ := rule_symbols hπ
    obtain ⟨hn, e⟩ := omega_name hT hK h1
    have hE := omegaRule_equiv hT hπ
    have hl := typ_len hE.1
    have hobs : (1 ≤ (omegaRule G s ρ).length ∧ (omegaRule G s ρ).length ≤ f) ∧
        Observed K (omegaRule G s ρ) := by
      rw [← hl]
      refine ⟨hn.1, ne_of_typ hE.1 hn.2.1, chi G s σ, (chi_accepts_rule hT hπ).1, ?_⟩
      exact hK (.inl (.inr ⟨(σ, ρ), hπ, rfl⟩))
    rw [e]
    refine der_link (z := ⟨omegaRule G s ρ, hobs⟩) ⟨hE.1, chi G s σ, ?_, ?_⟩ ?_
    · exact ⟨(chi_spec hT h1).1.1, hK (.inl (.inl ⟨σ, h1, rfl⟩))⟩
    · exact ⟨(chi_accepts_rule hT hπ).1, hK (.inl (.inr ⟨(σ, ρ), hπ, rfl⟩))⟩
    · obtain ⟨_, X, r, hr, h5, _⟩ := refined_rules hπ
      exact der_dec (hcap X r hr _ h5) (rule_tpl_omega hT hπ) (fun n hn => omega_pos hT (h2 n hn))
        rfl ih

/-- Proposition 3.5 for a tuple operator whose rank bound admits the ranks of G. -/
theorem witness_general (hT : Target G s f h) (hf : 1 ≤ f) {cap : ℕ → Prop} (h0 : cap 0)
    (hcap : ∀ X ρ, (X, ρ) ∈ G.rules → ∀ k ≤ ρ.rank, cap k) {K : Set (List A)}
    (hK : Wit G s ⊆ K) (hKL : K ⊆ lang G) : lang (MRec s K f cap) = lang G := by
  refine Set.Subset.antisymm (mrec_sound hf hT.le hT.sub h0 hKL).2 fun w hw => ?_
  by_cases hw0 : w = []
  · subst hw0
    exact der_empty (hK (.inr ⟨hw, rfl⟩))
  have hm : w ∈ langM G s := by rw [refined_language]; exact ⟨hw, hw0⟩
  obtain ⟨σ, hσ, h1, h2⟩ := hm
  obtain ⟨c1, v, hv, hv0, c2⟩ := chi_start hT hσ h1
  have hd := yields_reconstructed hT hK hcap h2
  rw [c2] at hd
  refine der_start (hK (.inl (.inl ⟨σ, hσ, ?_⟩))) hv0 hd
  rw [c1, c2]; simp [fill]

theorem wit_finite [Fintype N] [Fintype S] (hT : Target G s f h) {P : Finset (N × Rule A N)}
    (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) : (Wit G s).Finite := by
  classical
  -- the words are bounded in length, so there are finitely many
  have hV := symbols_finite (G := G) (s := s)
  let ℓ := hV.toFinset.sup fun σ => total (omega G s σ) + total (chi G s σ)
  have hℓ : ∀ σ ∈ VM G s, total (omega G s σ) + total (chi G s σ) ≤ ℓ := fun σ hσ =>
    Finset.le_sup (f := fun σ => total (omega G s σ) + total (chi G s σ)) (hV.mem_toFinset.mpr hσ)
  let r := P.sup fun x => x.2.rank + letters x.2.body.flatten
  have hr : ∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank + letters ρ.body.flatten ≤ r := fun X ρ hρ =>
    Finset.le_sup (f := fun x : N × Rule A N => x.2.rank + letters x.2.body.flatten)
      ((hP (X, ρ)).mp hρ)
  refine (List.finite_length_le A (r + (2 + r) * ℓ)).subset ?_
  have e : (2 + r) * ℓ = ℓ + ℓ + r * ℓ := by ring
  rintro w ((⟨σ, hσ, rfl⟩ | ⟨⟨σ, ρ⟩, hπ, rfl⟩) | hw)
  · have := hℓ σ hσ
    simp only [Set.mem_setOf_eq]
    rw [length_fill (chi_spec hT hσ).1.1.1]; omega
  · obtain ⟨h1, h2⟩ := rule_symbols hπ
    have h3 := hℓ σ h1
    have hTp := rule_tpl_omega hT hπ
    obtain ⟨_, X, r', hr', h5, h6⟩ := refined_rules hπ
    have h7 := hr _ _ hr'
    have h4 : total (omegaRule G s ρ) ≤ r + r * ℓ := by
      rw [omegaRule, Rule.eval, total_rows, sum_by_child _ ρ.rank _ hTp.bnd]
      refine Nat.add_le_add (by omega) ?_
      calc _ ≤ ∑ _i ∈ range ρ.rank, ℓ := Finset.sum_le_sum fun i hi => by
            have hi := mem_range.mp hi
            rw [hTp.ord i hi, List.map_map]
            have := hℓ _ (h2 i hi)
            exact le_trans (le_of_eq (total_eq_sum (omega G s (ρ.child i)))) (by omega)
        _ = ρ.rank * ℓ := by simp
        _ ≤ r * ℓ := Nat.mul_le_mul_right _ (by omega)
    change (fill (chi G s σ) (omegaRule G s ρ)).length ≤ _
    rw [length_fill (chi_accepts_rule hT hπ).1.1]; omega
  · have : w = [] := hw.2
    rw [this]; exact Nat.zero_le _

/-- Definition 2.6(a) for an operator given by the languages of its grammars. -/
def IsCharacteristic (Op : Set (List A) → Set (List A)) (L F : Set (List A)) : Prop :=
  F.Finite ∧ F ⊆ L ∧ ∀ K : Set (List A), K.Finite → F ⊆ K → K ⊆ L → Op K = L

/-- Proposition 3.5 as printed: Wit_≡(G^M) is a characteristic sample for MRec_{f,s}, for
MRec^{≤c}_{f,s} if r_G ≤ c, and for Rec_s if f = 1. -/
theorem witness_characteristic [Fintype N] [Fintype S] (hT : Target G s f h) (hf : 1 ≤ f)
    {P : Finset (N × Rule A N)} (hP : ∀ x, x ∈ G.rules ↔ x ∈ P) :
    IsCharacteristic (fun K => lang (MRecAll s K f)) (lang G) (Wit G s) ∧
    (∀ c, (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ c) →
      IsCharacteristic (fun K => lang (MRecCap s K f c)) (lang G) (Wit G s)) ∧
    (f = 1 → IsCharacteristic (fun K => lang (Rec s K)) (lang G) (Wit G s)) := by
  have h1 := wit_finite hT hP
  have h2 := wit_subset hT
  have h3 : ∀ K, Wit G s ⊆ K → K ⊆ lang G → lang (MRecAll s K f) = lang G := fun K a b =>
    witness_general hT hf trivial (fun _ _ _ _ _ => trivial) a b
  refine ⟨⟨h1, h2, fun K _ => h3 K⟩, fun c hc => ⟨h1, h2, fun K _ a b => ?_⟩, ?_⟩
  · exact witness_general hT hf (Nat.zero_le c) (fun X ρ hρ k hk => hk.trans (hc X ρ hρ)) a b
  · rintro rfl
    refine ⟨h1, h2, fun K _ a b => ?_⟩
    obtain ⟨e1, e2⟩ := lemma_3_2 s K (le_refl 2)
    exact (e1.trans e2).trans (h3 K a b)

/-! ### Corollary 3.6 -/

section Short
variable {A S : Type} [LinearOrder A] [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]

omit [LinearOrder A] [Fintype A] [Fintype S] [DecidableEq S] in
theorem Presents.target {N : Type*} [Fintype N] {G : Grammar A N} {s : PosWord A →ₙ* S}
    {f h t : ℕ} {P : Finset (N × Rule A N)} (hP : Presents s f h G P t) (hfh : f ≤ h) :
    Target G s f h := ⟨hP.fan, hfh, promise_iff.mpr hP.sub⟩

/-- Corollary 3.6 as printed: if h ≥ 2 or TC(s), then |ω_≡(A^{t,J})| and |χ_≡(A^{t,J})|₀ are bounded by one
polynomial in |G| and τ_rule, uniformly in the rank. -/
theorem short_representatives (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) :
    ∃ p : ℕ → ℕ, PolyB p ∧ ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N))
      (t : ℕ), Presents s f h G P t → ∀ σ ∈ VM G s,
        total (omega G s σ) ≤ p (size P + t) ∧ total (chi G s σ) ≤ p (size P + t) := by
  obtain ⟨p, hp, hN⟩ := General.short_representatives I s onto hf hfh ok
  refine ⟨p, hp, fun {N} _ G P t hP σ hσ => ?_⟩
  obtain ⟨M⟩ := hN G P t hP
  have hT := Presents.target hP hfh
  obtain ⟨vs, u, hn⟩ := id hσ
  have hl := hn.len
  have hnode : Node G (ofHom s) (sortOf (ofHom s) σ.1 vs u) vs u :=
    node_of_der hn.ctx hn.der ((trace_ne_iff hl).mpr hn.ne)
  have hname := M.ok _ _ _ hnode
  have hy : Yield (PM G s) σ (trace vs u).2 := by
    have := yield_of_der (s := s) hn.der vs hn.ctx hn.ne
    rwa [hn.sym, ← trace_tr hl] at this
  have he := equiv_iff.mpr (hname.equiv _ _ hnode)
  have h1 : total (omega G s σ) ≤ total (M.nx (sortOf (ofHom s) σ.1 vs u)) :=
    (omega_spec hσ).total_le ⟨_, hy, he⟩
  have he' := (omega_equiv hT hσ hy).trans he.symm
  have h2 : total (chi G s σ) ≤ total (M.nD (sortOf (ofHom s) σ.1 vs u)) := by
    refine (chi_spec hT hσ).total_le ?_
    rw [he'.2]
    exact ⟨⟨hname.len, hname.inner⟩, hname.acc⟩
  exact ⟨h1.trans hname.short, h2.trans hname.short'⟩

/-- Proposition 3.5 with Corollary 3.6: every word of Wit_≡(G^M) has polynomial length. -/
theorem witness_short (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) :
    ∃ p : ℕ → ℕ, PolyB p ∧ ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N))
      (t : ℕ), Presents s f h G P t → ∀ w ∈ Wit G s, w.length ≤ p (size P + t) := by
  obtain ⟨p, hp, h1⟩ := short_representatives I s onto hf hfh ok
  refine ⟨fun x => x + (2 + x) * p x, .add .id (.mul (.add (.const _) .id) hp), ?_⟩
  intro N _ G P t hP w hw
  refine (wit_length (Presents.target hP hfh) hP.thick (rank_le_size hP.table) (h1 G P t hP) w hw).trans ?_
  have h2 : 1 + max 1 (size P) ≤ 2 + (size P + t) := by omega
  have := Nat.mul_le_mul_right (p (size P + t)) h2
  dsimp only
  omega

end Short

end P13.Printed
