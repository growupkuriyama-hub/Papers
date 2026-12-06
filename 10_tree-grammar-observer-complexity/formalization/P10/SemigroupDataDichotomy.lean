import P10.SemigroupDichotomy

namespace P10
open scoped BigOperators

def PolynomialCharacteristic {S : Signature.{0}} {A : Type} [Finite S.Symbol]
    (a : Algebra S A) (F : Set (Term S) → Language (Term S)) : Prop :=
  ∃ c k : Nat, ∀ (Q : Type) [Fintype Q] (g : RTG S Q), (∀ q, g.productive q) →
    HSubstitutable a g.lang →
    ∃ U : Finset (Term S), CharSample F id g.lang (U : Set (Term S)) ∧
      (∑ t ∈ U, t.nodes) ≤ c*(g.grammarSize+g.ordinaryThickness+1)^k

theorem PolynomialTyped.characteristic {S : Signature.{0}} {A : Type}
    [Fintype A] [Fintype S.Symbol] {a : Algebra S A} (h : PolynomialTyped a)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    PolynomialCharacteristic a (Reconstruction.output a) := by
  obtain ⟨c,k,hc⟩ := h
  let q := Fintype.card A
  refine ⟨(q+q^r)*q*(1+r*c),k+2,?_⟩
  intro Q hQ g hp hsub
  let b := g.grammarSize+g.ordinaryThickness+1
  obtain ⟨U,hU,_,hu,hu'⟩ := g.characteristic_sample_bound a r (fun _ f _ _ => hr f) hsub
  have hm : Fintype.card Q ≤ b := (g.states_le_ruleCount hp).trans
    (g.ruleCount_le_grammarSize.trans (by dsimp [b]; omega))
  have hP : g.ruleCount ≤ b := g.ruleCount_le_grammarSize.trans (by dsimp [b]; omega)
  have hsum : Fintype.card Q*q+g.ruleCount*q^r ≤ b*(q+q^r) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hP)
  have hpow : 1 ≤ b^k := Nat.one_le_pow _ _ (by dsimp [b]; omega)
  have ht : 1+r*g.typedThickness a ≤ (1+r*c)*b^k := by
    calc
      _ ≤ 1+r*(c*b^k) := Nat.add_le_add_left (Nat.mul_le_mul_left r (hc Q g hp)) _
      _ ≤ b^k+r*(c*b^k) := Nat.add_le_add_right hpow _
      _ = _ := by ring
  refine ⟨U,hU,(hu.trans hu').trans ?_⟩
  calc
    _ ≤ (b*(q+q^r))*(b*q)*((1+r*c)*b^k) :=
      Nat.mul_le_mul (Nat.mul_le_mul hsum (Nat.mul_le_mul_right _ hm)) ht
    _ = _ := by change _ = _ * b^(k+2); rw [Nat.pow_add]; ring

theorem PolynomialCharacteristic.has_samples {S : Signature.{0}} {A : Type}
    [Finite S.Symbol] {a : Algebra S A} {F : Set (Term S) → Language (Term S)}
    (h : PolynomialCharacteristic a F) :
    ∀ L, InClass a L → ∃ U : Set (Term S), CharSample F id L U := by
  classical
  intro L ⟨⟨Q,iQ,g,hg⟩,hL⟩
  letI := iQ
  have ht : g.trim.lang = L := g.trim_lang.trans hg
  obtain ⟨c,k,h⟩ := h
  obtain ⟨U,hU,_⟩ := h g.TrimState g.trim g.trim_productive (ht.symm ▸ hL)
  exact ⟨U,ht ▸ hU⟩

theorem PolynomialCharacteristic.no_conjunctiveContext {S : Signature.{0}} {A : Type}
    [Fintype A] [Finite S.Symbol] {a : Algebra S A} {F : Set (Term S) → Language (Term S)}
    (hF : PolynomialCharacteristic a F) (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    ¬ HasConjunctiveContext a := by
  rintro ⟨d,P,R,h,hreal⟩
  have hhas := hF.has_samples
  obtain ⟨c,k,hbound⟩ := hF
  obtain ⟨C,hC⟩ := relative_conjunctive_exponential_lower a d P R h hreal
  let D := (1+r)*C+C+1
  obtain ⟨n,hn,hn'⟩ := two_pow_dominates (c*D^k) k
  obtain ⟨Q,iQ,g,hp,hP,hθ,_,hsub,hchar,_⟩ := hC n hn
  letI := iQ
  obtain ⟨U,hU,hu⟩ := hbound Q g hp hsub.2
  obtain ⟨t,ht,hnodes⟩ := hchar _ F id hhas (U : Set (Term S)) hU
  have hu' : t.nodes ≤ ∑ t ∈ U, t.nodes :=
    Finset.single_le_sum (fun x _ => Nat.zero_le x.nodes) ht
  have hsum : g.grammarSize+g.ordinaryThickness+1 ≤ D*(n+1) := by
    have hh := (g.grammarSize_le_rank r hr).trans (Nat.mul_le_mul_left (1+r) hP)
    calc
      _ ≤ (1+r)*(C*n+C)+C*(n+1)+1 := Nat.add_le_add_right (Nat.add_le_add hh hθ) _
      _ = ((1+r)*C+C)*(n+1)+1 := by ring
      _ ≤ ((1+r)*C+C)*(n+1)+(n+1) := Nat.add_le_add_left (by omega) _
      _ = _ := by dsimp only [D]; ring
  have hcontra := hnodes.trans (hu'.trans (hu.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum k))))
  rw [Nat.mul_pow,← mul_assoc] at hcontra
  exact (Nat.not_lt_of_ge hcontra) hn'

theorem MinimalTwoSidedIdeal.semigroup_data_dichotomy {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : MinimalTwoSidedIdeal K) :
    let a : Algebra (semigroupSignature A) A := semigroupObserver
    let Good := ∀ e : A, e*e=e → e ∈ K
    (Good ↔ PolynomialCharacteristic a (Reconstruction.output a)) ∧
    (Good ↔ ∃ F, PolynomialCharacteristic a F) := by
  intro a Good
  obtain ⟨hpoly,_,hno,_⟩ := hK.semigroup_dichotomy
  have hyes (h : Good) : PolynomialCharacteristic a (Reconstruction.output a) :=
    (hpoly.mp h).characteristic 2 semigroupSignature_arity_le
  have hneg (F) (h : PolynomialCharacteristic a F) : Good :=
    hno.mpr (h.no_conjunctiveContext 2 semigroupSignature_arity_le)
  exact ⟨⟨hyes,hneg _⟩,⟨fun h => ⟨_,hyes h⟩,fun ⟨F,h⟩ => hneg F h⟩⟩

end P10
