import P10.ReesRepresentation

namespace P10
open scoped BigOperators

theorem two_pow_dominates (c k : Nat) : ∃ n : Nat, 1 ≤ n ∧ c*(n+1)^k < 2^n := by
  have base (b : Nat) : b+1 ≤ 2^b := by
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ]; omega
  let b := 2*k+c+1
  let n := 2^(b+b)
  have hbase : (b+1)*(b+1) ≤ n := by
    rw [show n=2^(b+b) from rfl,Nat.pow_add]
    exact Nat.mul_le_mul (base b) (base b)
  have hlt : c+(b+b+1)*k < n := by
    have hg : c + (b+b+1)*k < (b+1)*(b+1) := by
      have h₁ : c ≤ (b+1)*c := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right c (by omega : 1 ≤ b+1)
      have h₂ : (b+b+1)*k ≤ (b+1)*2*k :=
        Nat.mul_le_mul_right k (by omega)
      calc
        _ ≤ (b+1)*c + (b+1)*2*k := Nat.add_le_add h₁ h₂
        _ = (b+1)*(c+2*k) := by ring
        _ ≤ (b+1)*b := Nat.mul_le_mul_left _ (by dsimp [b]; omega)
        _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) (by omega)
    exact hg.trans_le hbase
  have hn : 1 ≤ n := (Nat.le_add_left 1 _).trans (base _)
  have hn' : n+1 ≤ 2^(b+b+1) := by rw [Nat.pow_succ]; omega
  refine ⟨n,hn,?_⟩
  calc
    _ ≤ 2^c*(2^(b+b+1))^k := Nat.mul_le_mul
      ((Nat.le_succ c).trans (base c)) (Nat.pow_le_pow_left hn' _)
    _ = 2^(c+(b+b+1)*k) := by rw [Nat.pow_add 2 c,Nat.pow_mul 2 (b+b+1) k]
    _ < _ := Nat.pow_lt_pow_right (by decide) hlt

def PolynomialTyped {S : Signature.{0}} {A : Type} [Fintype A] [Finite S.Symbol]
    (a : Algebra S A) : Prop :=
  ∃ c k : Nat, ∀ (Q : Type) [Fintype Q] (g : RTG S Q), (∀ q, g.productive q) →
    g.typedThickness a ≤ c*(g.grammarSize+g.ordinaryThickness+1)^k

def HasConjunctiveContext {S : Signature.{0}} {A : Type} (a : Algebra S A) : Prop :=
  ∃ (d : TwoContext S) (P R : A → Prop), RelativeConjunction (d.eval a) P R ∧
    ∀ p, P p → ∃ t : Term S, t.eval a = p

theorem RTG.grammarSize_le_rank {S : Signature.{0}} {Q : Type}
    [Finite S.Symbol] [Finite Q] (g : RTG S Q) (r : Nat)
    (hr : ∀ f, S.arity f ≤ r) : g.grammarSize ≤ (1+r)*g.ruleCount := by
  classical
  unfold RTG.grammarSize RTG.ruleCount
  have h : (∑ z : g.Rules, (1+S.arity z.val.2.1)) ≤ ∑ _z : g.Rules, (1+r) :=
    by
      apply Finset.sum_le_sum
      intro z _
      exact Nat.add_le_add_left (hr z.val.2.1) 1
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using h

theorem PolynomialTyped.no_conjunctiveContext {S : Signature.{0}} {A : Type}
    [Fintype A] [Finite S.Symbol] {a : Algebra S A} (hn : PolynomialTyped a)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) : ¬ HasConjunctiveContext a := by
  rintro ⟨d,P,R,h,hreal⟩
  obtain ⟨c,k,hbound⟩ := hn
  obtain ⟨C,hC⟩ := relative_conjunctive_exponential_lower a d P R h hreal
  let D := (1+r)*C+C+1
  obtain ⟨n,hn,hn'⟩ := two_pow_dominates (c*D^k) k
  obtain ⟨Q,iQ,g,hp,hP,hθ,hτ,_,_,_⟩ := hC n hn
  letI := iQ
  have hsum : g.grammarSize+g.ordinaryThickness+1 ≤ D*(n+1) := by
    have hh := (g.grammarSize_le_rank r hr).trans (Nat.mul_le_mul_left (1+r) hP)
    calc
      _ ≤ (1+r)*(C*n+C)+C*(n+1)+1 := Nat.add_le_add_right (Nat.add_le_add hh hθ) _
      _ = ((1+r)*C+C)*(n+1)+1 := by ring
      _ ≤ ((1+r)*C+C)*(n+1)+(n+1) := Nat.add_le_add_left (by omega) _
      _ = _ := by dsimp only [D]; ring
  have hcontra := hτ.trans ((hbound Q g hp).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum k)))
  rw [Nat.mul_pow,← mul_assoc] at hcontra
  exact (Nat.not_lt_of_ge hcontra) hn'

theorem SequentialTower.polynomialTyped {S : Signature.{0}} {A : Type}
    [Fintype A] [Finite S.Symbol] {a : Algebra S A} {s n : Nat}
    (t : SequentialTower S s A a n) (r : Nat) (hrpos : 1 ≤ r)
    (hr : ∀ f, S.arity f ≤ r) : PolynomialTyped a := by
  let q := Fintype.card A
  let L := 1+(s-1)*q*r
  refine ⟨L^n,n+1,?_⟩
  intro Q hQ g hp
  let b := g.grammarSize+g.ordinaryThickness+1
  have hm : Fintype.card Q ≤ b :=
    (g.states_le_ruleCount hp).trans (g.ruleCount_le_grammarSize.trans (by dsimp [b]; omega))
  have hθ : g.ordinaryThickness+1 ≤ b := by dsimp [b]; omega
  have hpos : 1 ≤ b := by dsimp [b]; omega
  have hbase : 1+(s-1)*(Fintype.card Q*q)*r ≤ L*b := by
    calc
      _ ≤ 1+(s-1)*(b*q)*r :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm))) _
      _ ≤ b+(s-1)*(b*q)*r := Nat.add_le_add_right hpos _
      _ = _ := by dsimp only [L]; ring
  have h1 := g.typedThickness_sequentialTower a r s q n t (fun _ f _ _ => hr f) (le_refl q)
  have h2 := towerBudget_succ_le r s (Fintype.card Q*q) g.ordinaryThickness n hrpos
  calc
    _ ≤ (1+(s-1)*(Fintype.card Q*q)*r)^n*(g.ordinaryThickness+1) :=
      h1.trans ((Nat.le_succ _).trans h2)
    _ ≤ (L*b)^n*b := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hθ
    _ = _ := by rw [Nat.mul_pow,Nat.pow_succ,mul_assoc]

theorem MinimalTwoSidedIdeal.semigroup_dichotomy {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : MinimalTwoSidedIdeal K) :
    let a : Algebra (semigroupSignature A) A := semigroupObserver
    let Good := ∀ e : A, e*e=e → e ∈ K
    (Good ↔ PolynomialTyped a) ∧
    (Good ↔ ∃ s n, SequentialTower (semigroupSignature A) s A a n) ∧
    (Good ↔ ¬ HasConjunctiveContext a) ∧
    (Good ↔ ∀ e : A, e*e=e → IsGroupCorner e) := by
  intro a Good
  obtain ⟨G,I,J,hG,hI,hJ,⟨C⟩⟩ := hK.rees_representation
  letI := hG
  letI := hI
  letI := hJ
  have hseq (hi : Good) : ∃ s n, SequentialTower (semigroupSignature A) s A a n :=
    ⟨_,_,C.semigroup_tower hK.ideal hK.nonempty hi⟩
  have hpoly : (∃ s n, SequentialTower (semigroupSignature A) s A a n) → PolynomialTyped a :=
    fun ⟨_,_,h⟩ => h.polynomialTyped 2 (by decide) semigroupSignature_arity_le
  have hno : PolynomialTyped a → ¬ HasConjunctiveContext a :=
    fun h => h.no_conjunctiveContext 2 semigroupSignature_arity_le
  have hid (h : ¬ HasConjunctiveContext a) : Good := by
    intro e he
    by_contra hnot
    exact h (semigroupObserver_external_idempotent K hK.ideal hK.nonempty e he hnot)
  exact ⟨⟨fun h => hpoly (hseq h),fun h => hid (hno h)⟩,
    ⟨hseq,fun h => hid (hno (hpoly h))⟩,
    ⟨fun h => hno (hpoly (hseq h)),hid⟩,C.local_groups_iff hK.ideal hK.nonempty⟩

end P10
