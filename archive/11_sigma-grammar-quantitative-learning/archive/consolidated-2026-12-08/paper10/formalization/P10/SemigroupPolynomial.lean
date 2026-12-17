import P10.SemigroupTower
import P10.CharacteristicGroup

namespace P10
open scoped BigOperators

def semigroupWitnessBound (q size θ : Nat) : Nat :=
  (1+(q-1)*(size*q)*2)^(q+2)*(θ+1)

theorem semigroupSignature_arity_le {A : Type} (f : (semigroupSignature A).Symbol) :
    (semigroupSignature A).arity f ≤ 2 := by cases f <;> simp [semigroupSignature]

theorem ReesIdealChart.typedThickness_bound {A G I J Q : Type} [Semigroup A] [Fintype A]
    [Group G] [Nonempty I] [Nonempty J] [Fintype Q] {K : Set A}
    (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (hi : ∀ e : A, e*e=e → e ∈ K) (g : RTG (semigroupSignature A) Q) :
    g.typedThickness semigroupObserver ≤
      semigroupWitnessBound (Fintype.card A) (Fintype.card Q) g.ordinaryThickness := by
  have htower := C.semigroup_tower hK hKn hi
  rw [Nat.card_eq_fintype_card] at htower
  have hc := g.typedThickness_sequentialTower semigroupObserver 2 (Fintype.card A)
    (Fintype.card A) (Fintype.card A+2) htower (fun _ f _ _ => semigroupSignature_arity_le f) le_rfl
  exact hc.trans ((Nat.le_succ _).trans (towerBudget_succ_le 2 _ _ _ _ (by decide)))

theorem semigroupWitnessBound_mono (q size size' θ : Nat) (h : size ≤ size') :
    semigroupWitnessBound q size θ ≤ semigroupWitnessBound q size' θ := by
  unfold semigroupWitnessBound
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))) _) _)

theorem ReesIdealChart.typedThickness_of_grammarSize {A G I J Q : Type}
    [Semigroup A] [Fintype A] [Group G] [Nonempty I] [Nonempty J] [Fintype Q]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (hi : ∀ e : A, e*e=e → e ∈ K) (g : RTG (semigroupSignature A) Q)
    (hp : ∀ q, g.productive q) :
    g.typedThickness semigroupObserver ≤
      semigroupWitnessBound (Fintype.card A) g.grammarSize g.ordinaryThickness :=
  (C.typedThickness_bound hK hKn hi g).trans
    (semigroupWitnessBound_mono _ _ _ _ ((g.states_le_ruleCount hp).trans g.ruleCount_le_grammarSize))

theorem ReesIdealChart.characteristic_sample_polynomial {A G I J Q : Type}
    [Semigroup A] [Fintype A] [Group G] [Nonempty I] [Nonempty J] [Fintype Q]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (hi : ∀ e : A, e*e=e → e ∈ K) (g : RTG (semigroupSignature A) Q)
    (hp : ∀ q, g.productive q) (hsub : HSubstitutable semigroupObserver g.lang) :
    let q := Fintype.card A
    let s := g.grammarSize
    ∃ T : Finset (Term (semigroupSignature A)),
      CharSample (Reconstruction.output semigroupObserver) id g.lang
        (T : Set (Term (semigroupSignature A))) ∧
      (∑ t ∈ T, t.nodes) ≤ (s*q+s*q^2)*(s*q)*
        (1+2*semigroupWitnessBound q s g.ordinaryThickness) := by
  intro q s
  let a : Algebra (semigroupSignature A) A := semigroupObserver
  obtain ⟨T,hT,_,hb,hb'⟩ := g.characteristic_sample_bound a 2
    (fun _ f _ _ => semigroupSignature_arity_le f) hsub
  have hs : Fintype.card Q ≤ s := (g.states_le_ruleCount hp).trans g.ruleCount_le_grammarSize
  have hτ := C.typedThickness_of_grammarSize hK hKn hi g hp
  refine ⟨T,hT,(hb.trans hb').trans ?_⟩
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_right q hs)
      (Nat.mul_le_mul_right (q^2) g.ruleCount_le_grammarSize))
      (Nat.mul_le_mul_right q hs))
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hτ) 1)

end P10
