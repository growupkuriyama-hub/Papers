import P13.CompletionPolynomial

/-! Paper 13, Theorem 2.4, on the same counted presentations for
both the upper bound and the obstruction. -/
namespace P13.Completion
open P11.FixedTyping P13.Lower P13.MCFG P13.Observation
open P13.TupleContext

variable {A S T : Type*} [Semigroup S] [Semigroup T]
variable [Fintype A] [Fintype S] [Fintype T] [DecidableEq A]

omit [Fintype A] [Fintype T] [DecidableEq A] in
theorem one_slot_iff_type (t : PosWord A →ₙ* T) (C : Set T) (w : Word A) :
    Realizes t [.slot C] w ↔ extendTyping t w∈(fun z : T => (z : WithOne T)) '' C := by
  constructor
  · intro hr
    cases hr with
    | slot B v hv rest =>
      cases rest
      exact ⟨t v,hv,by rw [mul_one,extendTyping_pos]⟩
  · rintro ⟨z,hz,h⟩
    have hp : w≠1 := by
      intro he
      rw [he,map_one] at h
      exact WithOne.coe_ne_one h
    let v : PosWord A := ⟨w,hp⟩
    have hv : t v∈C := by
      have hh : (z : WithOne T)=extendTyping t v.val := h
      rw [extendTyping_pos] at hh
      exact (Option.some.inj hh) ▸ hz
    simpa only [mul_one] using Realizes.slot C v hv Realizes.nil

def PolynomialSingleSlot (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (C : Tests T) (f h : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ)
    (test : Set T), test∈C → Admitted s G τ f h → G.RuleRankLE 2 →
    (∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test) →
    ∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test ∧
      w.length≤c*(G.g+τ+1)^d

omit [Fintype A] [Fintype S] [Fintype T] [DecidableEq A] in
theorem completion_poly_restrict (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (C : Tests T) {f h : ℕ} :
    PolynomialCompletion s t C f h → PolynomialSingleSlot s t C f h := by
  classical
  rintro ⟨c,d,hB⟩
  refine ⟨c*2^d,d,?_⟩
  intro N _ G τ test hTest hAdm _ hF
  have hC : FamilyCovered C ([Atom.slot test] : List (Atom A T)) := by
    intro B hB
    simpa using (show B∈C from (Atom.slot.inj (List.mem_singleton.mp hB)).symm ▸ hTest)
  obtain ⟨w,hw,hp⟩ := hF
  obtain ⟨v,hv,hV,hLen⟩ := hB G τ [.slot test] hAdm hC ⟨w,hw,(one_slot_iff_type t test w).mpr hp⟩
  refine ⟨v,hv,(one_slot_iff_type t test v).mp hV,?_⟩
  change v.length≤c*(G.g+τ+1+1)^d at hLen
  have hSize : G.g+τ+1+1≤2*(G.g+τ+1) := by omega
  exact hLen.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left hSize d)).trans_eq
    (by rw [mul_pow,Nat.mul_assoc]))

omit [Fintype A] [Fintype S] [Fintype T] [DecidableEq A] in
theorem boundary_of_single_slot (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (hp : PolynomialSingleSlot s t C f h) : 2≤h ∨ RestrictedFibreCondition C t := by
  classical
  by_cases h₂ : 2≤h
  · exact .inl h₂
  · right
    have hh : h=1 := by omega
    have he : f=1 := by omega
    subst h f
    apply good_mcfg_rankTwo_oneSlot_implies_fibreCondition s t onto C
    obtain ⟨c,d,hl⟩ := hp
    refine ⟨c,d,?_⟩
    intro N _ G τ test hTest hGood hFan hRank hAll ht hs hF
    have hT : 0<τ := by
      obtain ⟨r,hr⟩ := hAll G.start
      obtain ⟨p,hP,hLen⟩ := ht G.start r hr
      exact p.weight_positive.trans_le hLen
    exact hl G τ test hTest ⟨hGood,fun X => (hFan X).le,hAll,hT,ht,hs⟩ hRank hF

theorem independent_observation_classification [DecidableEq S] [DecidableEq T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (onto : Function.Surjective t) {f h : ℕ} (hf : 0<f) (hfh : f≤h) :
    let boundary := 2≤h ∨ RestrictedFibreCondition C t
    (boundary ↔ PolynomialClasses h s t C) ∧
    (boundary ↔ PolynomialCompletion s t C f h) ∧
    (boundary ↔ PolynomialSingleSlot s t C f h) := by
  dsimp only
  have hc := completion_poly_of_boundary s t C onto hf hfh
  have hR := completion_poly_restrict s t C (f:=f) (h:=h)
  have hB := boundary_of_single_slot s t onto C hf hfh
  exact ⟨(restricted_classes_poly_iff s t C onto (hf.trans_le hfh)).symm,
    ⟨hc,hB ∘ hR⟩,⟨hR ∘ hc,hB⟩⟩

omit [Fintype S] [Fintype T] [DecidableEq A] in
theorem independent_observation_failure (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (C : Tests T) (onto : Function.Surjective t) {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (hBad : ¬(2≤h ∨ RestrictedFibreCondition C t)) :
    (∃ d>0, ∀ n>0, 2^n ≤ (restrictedClasses h s t C (d*n)).ncard) ∧
    ∃ test∈C, ∃ b : ℕ, ∀ n>0,
      ∃ (G : CountedMCFG A (Unit⊕Fin (n+1))) (τ : ℕ) (w : Word A),
        Admitted s G τ f h ∧ G.RuleRankLE 2 ∧ G.g+τ+1 ≤ b*n ∧
        w∈G.lang ∧ 2^n≤w.length ∧
        ∀ v∈G.lang, Realizes t [.slot test] v ↔ v=w := by
  have h₂ : ¬ 2≤h := fun hh => hBad (.inl hh)
  have hh : h=1 := by omega
  have he : f=1 := by omega
  subst h f
  have hF : ¬RestrictedFibreCondition C t := fun hF => hBad (.inr hF)
  refine ⟨restricted_classes_one_exp s t C hF,?_⟩
  obtain ⟨test,hTest,b,hB⟩ := independent_test_good_mcfg_family s t onto C hF
  refine ⟨test,hTest,b,fun n hn => ?_⟩
  obtain ⟨G,τ,w,hGood,hFan,hRank,hAll,hT,hSub,hSize,hW,hLen,hOnly⟩ := hB n hn
  have hPos : 0<τ := by
    obtain ⟨r,hr⟩ := hAll G.start
    obtain ⟨p,_,hP⟩ := hT G.start r hr
    exact p.weight_positive.trans_le hP
  exact ⟨G,τ,w,⟨hGood,fun X => (hFan X).le,hAll,hPos,hT,hSub⟩,hRank,hSize,hW,hLen,
    fun v hv => (one_slot_iff_type t test v).trans (hOnly v hv)⟩

end P13.Completion
