import P10.ReesGroupLayer
import P10.TowerTransport

namespace P10

def semigroupIdealStage {A : Type} [Semigroup A] (K : Set A) (n : Nat) : Set A :=
  K ∪ { y | ∃ (x : A) (xs : List A), n ≤ xs.length+1 ∧ xs.foldl (· * ·) x = y }

theorem semigroupIdealStage_subset {A : Type} [Semigroup A] (K : Set A) (n : Nat) :
    semigroupIdealStage K (n+1) ⊆ semigroupIdealStage K n := by
  intro x hx
  rcases hx with hx | ⟨y,ys,hy,rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨y,ys,by omega,rfl⟩

theorem semigroupIdealStage_left {A : Type} [Semigroup A] {K : Set A}
    (hK : TwoSidedIdeal K) (n : Nat) (x y : A) (hy : y ∈ semigroupIdealStage K n) :
    x*y ∈ semigroupIdealStage K (n+1) := by
  rcases hy with hy | ⟨a,as,ha,rfl⟩
  · exact Or.inl (hK.1 _ _ hy)
  · refine Or.inr ⟨x,a::as,by simp; omega,?_⟩
    exact semigroup_foldl_mul as x a

theorem semigroupIdealStage_right {A : Type} [Semigroup A] {K : Set A}
    (hK : TwoSidedIdeal K) (n : Nat) (x y : A) (hx : x ∈ semigroupIdealStage K n) :
    x*y ∈ semigroupIdealStage K (n+1) := by
  rcases hx with hx | ⟨a,as,ha,rfl⟩
  · exact Or.inl (hK.2 _ _ hx)
  · exact Or.inr ⟨a,as++[y],by simp; omega,by simp [List.foldl_append]⟩

theorem semigroupIdealStage_ideal {A : Type} [Semigroup A] {K : Set A}
    (hK : TwoSidedIdeal K) (n : Nat) : TwoSidedIdeal (semigroupIdealStage K n) :=
  ⟨fun x y hy => semigroupIdealStage_subset K n (semigroupIdealStage_left hK n x y hy),
    fun x y hx => semigroupIdealStage_subset K n (semigroupIdealStage_right hK n x y hx)⟩

theorem semigroupIdealStage_stabilizes {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : TwoSidedIdeal K) (hi : ∀ e : A, e*e=e → e ∈ K) :
    semigroupIdealStage K (Fintype.card A+1) = K := by
  ext x
  constructor
  · rintro (hx | ⟨a,as,hl,rfl⟩)
    · exact hx
    · exact semigroup_long_products_mem_ideal K hK hi a as (by omega)
  · exact Or.inl

theorem semigroupIdealStage_sequentialTower {A : Type} [Semigroup A] [Finite A]
    {K : Set A} (hK : TwoSidedIdeal K) (hKn : K.Nonempty) (n : Nat) :
    let e := (semigroupIdealStage_ideal hK (n+1)).reesCongruence
    SequentialTower (semigroupSignature A) (Nat.card A) (Quotient e.eqv) e.quotAlg n := by
  induction n with
  | zero =>
    intro e
    apply SequentialTower.top
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := e.toQuot_surjective x
    obtain ⟨y,rfl⟩ := e.toQuot_surjective y
    exact e.toQuot_eq.mpr (Or.inr ⟨Or.inr ⟨x,[],by simp,rfl⟩,Or.inr ⟨y,[],by simp,rfl⟩⟩)
  | succ n ih =>
    intro e
    let lower := semigroupIdealStage K (n+2)
    have hlow : TwoSidedIdeal lower := semigroupIdealStage_ideal hK (n+2)
    have hln : lower.Nonempty := by
      obtain ⟨k,hk⟩ := hKn
      exact ⟨k,Or.inl hk⟩
    obtain ⟨d,hd,hf⟩ := semigroupReesAdjacent hlow
      (semigroupIdealStage_subset K (n+1)) hln
      (semigroupIdealStage_right hK (n+1)) (semigroupIdealStage_left hK (n+1))
    exact SequentialTower.factor_step e (semigroupIdealStage_ideal hK (n+1)).reesCongruence
      d hf hd.sequential ih

theorem semigroup_idealQuotient_tower {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : TwoSidedIdeal K) (hKn : K.Nonempty) (hi : ∀ e : A, e*e=e → e ∈ K) :
    let e := hK.reesCongruence
    SequentialTower (semigroupSignature A) (Nat.card A) (Quotient e.eqv) e.quotAlg (Fintype.card A) := by
  intro e
  have h := semigroupIdealStage_sequentialTower hK hKn (Fintype.card A)
  have he (L : Set A) (hl : TwoSidedIdeal L) (he : L=K) : hl.reesCongruence=e := by
    subst L
    rfl
  rw [he _ _ (semigroupIdealStage_stabilizes hK hi)] at h
  exact h

theorem ReesIdealChart.semigroup_tower {A G I J : Type}
    [Semigroup A] [Fintype A] [Group G] [Nonempty I] [Nonempty J]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (hi : ∀ e : A, e*e=e → e ∈ K) :
    SequentialTower (semigroupSignature A) (Nat.card A) A semigroupObserver (Fintype.card A+2) := by
  let e := C.outerCongruence hK
  obtain ⟨d,hd,hf⟩ := C.rectangularQuotient_spec hK
  have h := SequentialTower.factor_step e hK.reesCongruence d hf hd.sequential
    (semigroup_idealQuotient_tower hK hKn hi)
  exact .layer e (C.outer_sequentialAbelian hK)
    (fun p => Finite.card_le_of_injective (fun (q : {q : A // e.eqv.r p q}) => q.val)
      (fun _ _ he => Subtype.ext he)) h

end P10
