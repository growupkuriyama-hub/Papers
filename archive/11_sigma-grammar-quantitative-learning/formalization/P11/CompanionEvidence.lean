import P11.CompanionWordOperator
import P11.ExecutableWordEvidence
import P11.LowerBinaryRepresentative

/-! Corollary 7.1 via semantic transfer on every finite dataset.
The alternative proof uses the checked evidence upper bound for the
quotient grammar and preserves its exact samples and their costs. -/
namespace P11.FixedTyping.Companion

open FreeMonoid NullableBinaryCFG DirectWordRec
open BinaryCFG (manuscriptSentinelDegree)

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
local instance : DecidableEq (FreeMonoid A) := wordListDecEq

def finiteLanguage (s : PosWord A →ₙ* S) (D : Finset (FreeMonoid A)) : Set (FreeMonoid A) :=
  (recGrammar s (D.image FreeMonoid.toList)).lang

theorem finiteLanguage_eq (s : PosWord A →ₙ* S) (D : Finset (FreeMonoid A)) :
    finiteLanguage s D = (DirectWordRec.grammar (extendTyping s) D).lang := by
  rw [finiteLanguage,companion_lang,data_of_image]

/-- A set-driven interface. The assignment off finite datasets is
irrelevant to characteristics and is fixed to the empty language. -/
noncomputable def languageOperator (s : PosWord A →ₙ* S) (D : Set (FreeMonoid A)) :
    Set (FreeMonoid A) := by
  classical
  exact if h : D.Finite then finiteLanguage s h.toFinset else ∅

theorem languageOperator_eq (s : PosWord A →ₙ* S) {D : Set (FreeMonoid A)} (h : D.Finite) :
    languageOperator s D = (DirectWordRec.grammar (extendTyping s) D).lang := by
  classical
  rw [languageOperator,dif_pos h,finiteLanguage_eq,Set.Finite.coe_toFinset]

/-- Every finite characteristic set transfers both ways. This is
language semantics, not an identification of hypothesis grammars. -/
theorem characteristic_iff (s : PosWord A →ₙ* S) (L : Set (FreeMonoid A))
    (F : Finset (FreeMonoid A)) :
    CharSample (languageOperator s) id L F ↔ Characteristic (extendTyping s) L F := by
  constructor
  · rintro ⟨_,hFL,h⟩
    refine ⟨hFL,?_⟩
    intro D hFD hDL
    have hf : (D : Set (FreeMonoid A)).Finite := D.finite_toSet
    rw [← languageOperator_eq s hf]
    exact h D hf hFD hDL
  · rintro ⟨hFL,h⟩
    refine ⟨F.finite_toSet,hFL,?_⟩
    intro D hf hFD hDL
    change languageOperator s D = L
    rw [languageOperator_eq s hf,← hf.coe_toFinset]
    exact h hf.toFinset (fun w hw => hf.mem_toFinset.mpr (hFD hw))
      (by simpa only [Set.Finite.coe_toFinset])

theorem accepts_companion (s : PosWord A →ₙ* S) (D : Finset (FreeMonoid A)) (w : FreeMonoid A) :
    accepts (extendTyping s) D w = true ↔ w ∈ finiteLanguage s D := by
  rw [finiteLanguage_eq]
  exact accepts_spec _ _ _

theorem finite_sound (s : PosWord A →ₙ* S) {D : Finset (FreeMonoid A)}
    {L : Set (FreeMonoid A)} (hD : (D : Set (FreeMonoid A)) ⊆ L) (hL : PositiveWordSubst L s) :
    finiteLanguage s D ⊆ L := by
  rw [finiteLanguage_eq]
  exact (word_soundness_and_coverage hD hL).1

theorem finite_monotone (s : PosWord A →ₙ* S) {D E : Finset (FreeMonoid A)} (h : D ⊆ E) :
    finiteLanguage s D ⊆ finiteLanguage s E := by
  rw [finiteLanguage_eq,finiteLanguage_eq]
  exact monotonicity (fun w hw => h hw)

variable [Fintype S]

/-- The encoded characteristic evidence is bounded by the same
explicit degree as for the primary word reconstruction. -/
theorem encoded_degree (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) :
    ∃ c, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A) (T : ℕ),
      G.lang.Nonempty → PositiveWordSubst G.lang s → G.HasShort T →
      ∃ F : Finset (FreeMonoid A), CharSample (languageOperator s) id G.lang F ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.presentationSize+T+2)^(3*manuscriptSentinelDegree (Fintype.card S)+4) := by
  obtain ⟨c,h⟩ := GeneralCFG.executable_word_evidence_degree K s onto hF
  refine ⟨c,?_⟩
  intro N _ _ G T hL hSub hT
  obtain ⟨F,σ,hF,_,_,hCost,_⟩ := h G T hL hSub hT
  exact ⟨F,(characteristic_iff s G.lang F).mpr hF,hCost⟩

/-- One constant and one degree for the whole fixed-typing slice. -/
def UniformBudget (s : PosWord A →ₙ* S) (cost : FreeMonoid A → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : GeneralCFG N A) (T : ℕ),
    G.lang.Nonempty → PositiveWordSubst G.lang s → G.HasShort T →
    ∃ F : Finset (FreeMonoid A), CharSample (languageOperator s) id G.lang F ∧
      (∑ w ∈ F, cost w) ≤ c*(G.presentationSize+T+2)^d

omit [Fintype A] [Fintype S] [DecidableEq S] in
private theorem total_datum_le_raw_add_one (F : Finset (FreeMonoid A)) :
    (∑ w ∈ F, datumCost w) ≤ (∑ w ∈ F, w.length)+1 := by
  have hc (w : FreeMonoid A) :
      datumCost w = w.length + (if w=1 then 1 else 0) := by
    by_cases h : w=1
    · subst w
      simp [datumCost]
    · have hl : 1 ≤ w.length := Nat.pos_of_ne_zero (fun hw => h (length_eq_zero.mp hw))
      simp [datumCost,max_eq_right hl,h]
  simp only [hc,Finset.sum_add_distrib,Finset.sum_ite_eq']
  split <;> omega

omit [Fintype A] [Fintype S] [DecidableEq S] in
theorem UniformBudget.monotone {s : PosWord A →ₙ* S} {f g : FreeMonoid A → ℕ}
    (h : UniformBudget s g) (le : ∀ w, f w ≤ g w) :
    UniformBudget s f := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,d,?_⟩
  intro N _ G T hL hSub hT
  obtain ⟨F,hF,hC⟩ := h G T hL hSub hT
  exact ⟨F,hF,(Finset.sum_le_sum (fun w _ => le w)).trans hC⟩

/-- Corollary 7.1, stated for total length with no charge on epsilon.
The lower bound remains valid because a set contains at most one
epsilon and the two costs differ by at most one. -/
theorem fibreCondition_iff_raw_budget (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) :
    FibreCondition K s ↔ UniformBudget s (fun w => w.length) := by
  constructor
  · intro hF
    obtain ⟨c,h⟩ := encoded_degree K s onto hF
    refine ⟨c,3*manuscriptSentinelDegree (Fintype.card S)+4,?_⟩
    intro N _ G T hL hSub hT
    classical
    obtain ⟨F,hF,hC⟩ := h G T hL hSub hT
    exact ⟨F,hF,(Finset.sum_le_sum (fun _ _ => Nat.le_succ _)).trans hC⟩
  · rintro ⟨c,d,h⟩
    by_contra hf
    apply LowerEvidenceWitness.not_F_no_uniform_characteristic K s onto hf (c+1) d
      (languageOperator s) id
    intro N _ G hL hSub T hT
    obtain ⟨F,hF,hC⟩ := h G T hL hSub hT
    have hp : 1 ≤ (G.presentationSize+T+2)^d := Nat.one_le_pow _ _ (by omega)
    refine ⟨F,hF,(total_datum_le_raw_add_one F).trans ?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hC hp

/-- The encoded size convention of the companion ($|w|+1$) gives
the same boundary. -/
theorem fibreCondition_iff_encoded_budget (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) :
    FibreCondition K s ↔ UniformBudget s (fun w => w.length+1) := by
  constructor
  · intro hF
    obtain ⟨c,h⟩ := encoded_degree K s onto hF
    refine ⟨c,3*manuscriptSentinelDegree (Fintype.card S)+4,?_⟩
    intro N _ G T hL hSub hT
    classical
    exact h G T hL hSub hT
  · intro h
    exact (fibreCondition_iff_raw_budget K s onto).mpr
      (h.monotone (fun _ => Nat.le_succ _))

omit [Fintype S] in
/-- The first-repeat convention transfers with the same code sequence,
now interpreted by the companion grammar. This is not a claim about
the companion's different conservative learner. -/
theorem first_repeat_companion_lock (s : PosWord A →ₙ* S) {L : Set (FreeMonoid A)}
    {F : Finset (FreeMonoid A)} (hL : L.Nonempty)
    (hF : CharSample (languageOperator s) id L F) :
    ∃ a ∈ F, (∀ w ∈ F, a.length+1 ≤ w.length+1) ∧
      ∃ σ, SemanticLock (executableMachine (extendTyping s)).hyp (finiteLanguage s) L σ ∧
        (σ.map fun w => w.length+1).sum = (∑ w ∈ F, (w.length+1)) + (a.length+1) := by
  have eql : finiteLanguage s = (executableMachine (extendTyping s)).lang :=
    funext (finiteLanguage_eq s)
  rw [eql]
  exact executableMachine_cheapest_lock hL ((characteristic_iff s L F).mp hF)

end P11.FixedTyping.Companion
