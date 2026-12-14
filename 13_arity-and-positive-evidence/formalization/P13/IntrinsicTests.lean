import P13.DiagnosticClassification

/-! The restricted test property depends on the actual recognized
slot languages, not the multiplication table used to name them. -/
namespace P13.Diagnostics
open P11.FixedTyping P13.Observation P13.Completion

variable {A S T U : Type*} [Semigroup S] [Semigroup T] [Semigroup U]

def testLanguage (t : PosWord A →ₙ* T) (test : Set T) : Set (Word A) :=
  {w | extendTyping t w∈(fun z : T => (z : WithOne T)) '' test}

def familyLanguages (t : PosWord A →ₙ* T) (C : Tests T) : Set (Set (Word A)) :=
  testLanguage t '' C

theorem transport_singleSlot [Fintype A] [DecidableEq A] [Fintype S] [Fintype T] [Fintype U]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (u : PosWord A →ₙ* U)
    (C : Tests T) (D : Tests U) {f h : ℕ}
    (hFamily : familyLanguages u D⊆familyLanguages t C)
    (hPoly : PolynomialSingleSlot s t C f h) : PolynomialSingleSlot s u D f h := by
  obtain ⟨c,d,hB⟩ := hPoly
  refine ⟨c,d,?_⟩
  intro N _ G τ test hTest hAdm hRank hFeas
  obtain ⟨query,hQ,hEq⟩ := hFamily ⟨test,hTest,rfl⟩
  obtain ⟨w,hw,hType⟩ := hFeas
  have hw' : w∈testLanguage t query :=
    hEq.symm ▸ (show w∈testLanguage u test from hType)
  obtain ⟨v,hV,hTV,hLen⟩ := hB G τ query hQ hAdm hRank ⟨w,hw,hw'⟩
  have hv' : v∈testLanguage u test := hEq ▸ (show v∈testLanguage t query from hTV)
  exact ⟨v,hV,hv',hLen⟩

theorem recognizing_morphism_invariant [Fintype A] [DecidableEq A] [Fintype S]
    [Fintype T] [Fintype U] [DecidableEq S] [DecidableEq T] [DecidableEq U]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (u : PosWord A →ₙ* U)
    (ontoT : Function.Surjective t) (ontoU : Function.Surjective u)
    (C : Tests T) (D : Tests U) (hEq : familyLanguages t C=familyLanguages u D) :
    RestrictedFibreCondition C t ↔ RestrictedFibreCondition D u := by
  have hT : RestrictedFibreCondition C t ↔ PolynomialSingleSlot s t C 1 1 := by
    have he := (independent_observation_classification s t C ontoT (f:=1) (h:=1)
      (by decide) (by decide)).2.2
    simpa only [show ¬ 2≤(1:ℕ) by decide,false_or] using he
  have hU : RestrictedFibreCondition D u ↔ PolynomialSingleSlot s u D 1 1 := by
    have he := (independent_observation_classification s u D ontoU (f:=1) (h:=1)
      (by decide) (by decide)).2.2
    simpa only [show ¬ 2≤(1:ℕ) by decide,false_or] using he
  exact hT.trans ((Iff.intro (transport_singleSlot s t u C D hEq.ge)
    (transport_singleSlot s u t D C hEq.le)).trans hU.symm)

theorem separate_tests (t : PosWord A →ₙ* T) (C : Tests T) :
    RestrictedFibreCondition C t ↔ ∀ test∈C, RestrictedFibreCondition {test} t := by
  constructor
  · intro h test hTest
    exact smaller_family (C:={test}) (D:=C) (fun B hB => (Set.mem_singleton_iff.mp hB).symm ▸ hTest) h
  · intro h e he
    obtain ⟨hid,k,hK,test,hTest,p,q,hPass,hFail⟩ := he
    exact h test hTest e ⟨hid,k,hK,test,Set.mem_singleton _,p,q,hPass,hFail⟩

end P13.Diagnostics
